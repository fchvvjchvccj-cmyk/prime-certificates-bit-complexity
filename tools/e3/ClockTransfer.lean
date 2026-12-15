import tools.e3.ClockLaw
namespace BitRace.Replay.Composite.Clock
open Columns Finset

/-- 单次生成费用减去成功奖励。输出失败字照常付费。 -/
def net (B : ℚ) : Tree → ℚ
  | .halt ok => 1 - if ok then B else 0
  | .tick t => net B t + 1
  | .fork l r => (net B l + net B r)/2 + 2

theorem delay (B : ℚ) (n : ℕ) (t : Tree) : net B (pad n t) = net B t + n := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    rw [show pad (n+1) t = Tree.tick (pad n t) from Function.iterate_succ_apply' _ _ _,net,ih]
    push_cast
    ring

def term (B : ℚ) (t : Tree) (z : Bits) :=
  weight z * ((t.cost z : ℚ) - if t.accept z then B else 0)

theorem branch (B : ℚ) (l r : Tree) (d : Bool) :
    ∑ z ∈ (if d then r else l).leaves.image (List.cons d), term B (.fork l r) z =
    (∑ z ∈ (if d then r else l).leaves, term B (if d then r else l) z)/2 + 1 := by
  rw [sum_image (by intro a _ b _ h; exact (List.cons.inj h).2),← (if d then r else l).mass_one,
    sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  cases d <;> simp [term,Tree.cost,Tree.time,Tree.accept,weight,pow_succ] <;> ring!

theorem account (B : ℚ) (t : Tree) : net B t = ∑ z ∈ t.leaves, term B t z := by
  induction t with
  | halt ok => simp [net,Tree.leaves,term,Tree.cost,Tree.time,Tree.accept,weight]
  | tick t ih =>
    rw [net,ih,← t.mass_one,← sum_add_distrib,Tree.leaves]
    apply sum_congr rfl
    intro z _
    simp only [term,Tree.cost,Tree.time,Tree.accept,Nat.cast_add,Nat.cast_one]
    ring!
  | fork l r il ir =>
    have hd : Disjoint (l.leaves.image (List.cons false)) (r.leaves.image (List.cons true)) := by
      rw [disjoint_left]
      rintro _ hx hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      simp at hy
    rw [net,il,ir,Tree.leaves,sum_union hd]
    have a := branch B l r false
    have b := branch B l r true
    simp only [Bool.false_eq_true,ite_false,ite_true] at a b
    rw [a,b]
    ring

theorem balance (B : ℚ) (t : Tree) : net B t =
    ∑ z ∈ t.leaves, weight z * t.cost z - B*t.mass := by
  rw [account,Tree.mass,Tree.good,sum_filter,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  unfold term
  split <;> ring!

/-- 最大观察树。空值表示到期仍未结束。 -/
inductive Play
  | leaf (ok : Option Bool)
  | ask (l r : Play)

def ready : Play → ℕ → Prop
  | .leaf none,k => k=0
  | .leaf (some _),_ => True
  | .ask l r,k => 0 < k ∧ ready l (k-1) ∧ ready r (k-1)

def clip (a : ℕ) : Play → ℕ → Tree
  | .leaf ok,_ => .halt (ok.getD false)
  | .ask _ _,0 => .halt false
  | .ask l r,k+1 => pad a (.fork (clip a l k) (clip a r k))

def expect (r : ℕ) : Play → ℚ
  | .leaf _ => 0
  | .ask l u => (expect r l + expect r u)/2 + r

def potential : Play → ℚ
  | .leaf v => if v.getD true then 1 else 0
  | .ask l r => (potential l + potential r)/2

def mix (B : ℚ) (a m e : ℕ) (p : Play) (i : ℕ) : ℚ :=
  (↑(min e (pick i*m)*(a+2)):ℚ) + if pick i*m < e then 1 else net B (clip a p (pick i*m-e))

theorem split_mix (B : ℚ) (a m e i : ℕ) (l r : Play) :
    mix B a m e (.ask l r) i =
      (mix B a m (e+1) l i + mix B a m (e+1) r i)/2 := by
  unfold mix
  by_cases z : pick i*m ≤ e
  · rw [min_eq_right z,min_eq_right (by omega : pick i*m ≤ e+1),Nat.sub_eq_zero_of_le z,
      Nat.sub_eq_zero_of_le (show pick i*m ≤ e+1 by omega)]
    rw [ite_eq_left (by omega : pick i*m < e+1)]
    simp [clip,net,z]
  · rw [ite_eq_right (by omega : ¬ pick i*m < e),ite_eq_right (by omega : ¬ pick i*m < e+1),
      ite_eq_right (by omega : ¬ pick i*m < e+1),min_eq_left (by omega : e ≤ pick i*m),min_eq_left (by omega : e+1 ≤ pick i*m),
      show pick i*m-e=pick i*m-(e+1)+1 by omega,clip,delay,net]
    push_cast
    ring


theorem transfer {B : ℚ} {a m : ℕ} (hb : 0 ≤ B) (hm : 0 < m)
    (ratio : 243*B ≤ 4096*↑(m*(a+2))) (p : Play) (e : ℕ) (ht : ready p (16*m-e)) :
    avg (mix B a m e p) ≤ 1+5/3*((↑(e*(a+2)):ℚ)+expect (a+2) p) - B*potential p := by
  induction p generalizing e with
  | leaf v =>
    have u : avg (mix B a m e (.leaf v)) ≤ avg (fun i =>
        charge B (m*(a+2)) (e*(a+2)) i + (1 - B * potential (.leaf v))) := by
      apply avg_le
      intro i hi
      have t := Nat.mul_le_mul_right m (range_pick i hi).2
      have f : pick i*(m*(a+2)) ≤ e*(a+2) ↔ pick i*m ≤ e := by
        rw [← mul_assoc,Nat.mul_le_mul_right_iff (by omega : 0 < a+2)]
      unfold mix charge
      rw [if_congr f rfl rfl,← mul_assoc,show min (e*(a+2)) (pick i*m*(a+2)) = min e (pick i*m)*(a+2) by
        rcases le_total e (pick i*m) with d|d
        · rw [min_eq_left d,min_eq_left (Nat.mul_le_mul_right _ d)]
        · rw [min_eq_right d,min_eq_right (Nat.mul_le_mul_right _ d)]]
      cases v with
      | none =>
        have g : pick i*m ≤ e := by simp only [ready] at ht; omega
        simp [potential,clip,net,g]
      | some d =>
        cases d <;> simp only [potential,clip,net,Option.getD_some,Bool.false_eq_true,ite_false,ite_true]
        all_goals split_ifs <;> first | omega | linarith
    have g := pointwise hb (Nat.mul_pos hm (by omega)) ratio (e*(a+2))
    rw [show avg (fun i => charge B (m*(a+2)) (e*(a+2)) i + (1 - B * potential (.leaf v))) =
      avg (charge B (m*(a+2)) (e*(a+2))) + (1-B*potential (.leaf v)) by
        have c := constant (1-B*potential (.leaf v))
        unfold avg at *
        rw [sum_add_distrib,add_div,c]] at u
    rw [expect]
    linarith
  | ask l r il ir =>
    rw [ready,Nat.sub_sub] at ht
    specialize il (e+1) ht.2.1
    specialize ir (e+1) ht.2.2
    rw [show avg (mix B a m e (.ask l r)) =
        (avg (mix B a m (e+1) l)+avg (mix B a m (e+1) r))/2 by
          simp only [avg,split_mix,← sum_div,sum_add_distrib];ring,expect,potential]
    push_cast at il ir ⊢
    linarith

end BitRace.Replay.Composite.Clock

import tools.e3.ClockPay
namespace BitRace.Replay.Composite.Clock
open Columns Finset

open ForceLoop
def natural : Play → Bits → Bool
  | .leaf v,z => v.getD false && z.isEmpty
  | .ask _ _,[] => false
  | .ask l _,false::z => natural l z
  | .ask _ r,true::z => natural r z

theorem keep (t : Tree) (k : ℕ) (z : Bits) : (pad k t).accept z = t.accept z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pad,Function.iterate_succ_apply',Tree.accept];exact ih

theorem preserve (p : Play) (a k : ℕ) (z : Bits) :
    (clip a p k).accept z = true ↔ natural p z = true ∧ z.length ≤ k := by
  induction p generalizing k z with
  | leaf v => cases z <;> simp [clip,Tree.accept,natural]
  | ask l r il ir =>
    cases k with
    | zero => cases z with
      | nil => simp [clip,Tree.accept,natural]
      | cons => simp [clip,Tree.accept]
    | succ k =>
      rw [clip,keep]
      cases z with
      | nil => simp [Tree.accept,natural]
      | cons d z => cases d <;> simp [Tree.accept,natural,il,ir]

theorem extract {F : ℕ → Tree} {k i : ℕ} {c : Bits} (ok : (draw F k i).accept c = true) :
    ∃ j z, i ≤ j ∧ j < i+2^k ∧ c.length=k+List.length z ∧ (F j).accept z = true := by
  induction k generalizing i c with
  | zero => exact ⟨i,c,le_rfl,by simp,by simp,ok⟩
  | succ k ih =>
    rw [draw] at ok
    cases c with
    | nil => contradiction
    | cons d c =>
      rw [pow_succ,List.length_cons]
      cases d
      · obtain ⟨j,z,h,l,e,a⟩ := ih (i:=i) (c:=c) ok
        exact ⟨j,z,h,by omega,by omega,a⟩
      · obtain ⟨j,z,h,l,e,a⟩ := ih (i:=i+2^k) (c:=c) ok
        exact ⟨j,z,by omega,by omega,by omega,a⟩

theorem longest (F : ℕ → Tree) (k : ℕ) (z : Bits) :
    (draw F k 0).accept (List.replicate k false ++ z) = (F 0).accept z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [draw,List.replicate_succ,List.cons_append,Tree.accept];exact ih

variable {Q : Type} (P : Core Q wide) (enc : Bits → Row wide)

theorem accepted {n : ℕ} {c : Bits} (ok : (tree P enc n).accept c=true) :
    ∃ z, natural (history P enc n) z=true ∧ c.length=12+z.length ∧ z.length ≤ 288*cols n.size := by
  rw [tree,keep] at ok
  obtain ⟨i,z,_,hi,e,t⟩ := extract ok
  rw [body,length,preserve] at t
  refine ⟨z,t.1,e,t.2.trans ?_⟩
  have u := Nat.mul_le_mul_right (18*cols n.size) (range_pick i hi).2
  exact u.trans_eq (by ring)

theorem recovered {n : ℕ} {z : Bits} (h : natural (history P enc n) z=true)
    (le : z.length ≤ 288*cols n.size) : (tree P enc n).accept (List.replicate 12 false ++ z) = true := by
  have g : pick 0=16 := by
    have a := (tail 0 15).mpr (by decide +kernel)
    have b := (range_pick 0 (by decide)).2
    omega
  rw [tree,keep,longest,body,length,preserve,g,show 16*(18*cols n.size)=288*cols n.size by ring]
  exact ⟨h,le⟩

def Sound := ∀ n z, natural (history P enc n) z=true → n.Prime

theorem reduce [Fintype Q] {b₀ : ℕ} (big : 2097152 ≤ b₀) (safe : Sound P enc)
    (small : ∀ p : ℕ, p.Prime → p.size < b₀ →
      ∃ z, natural (history P enc p) z=true ∧ z.length ≤ 288*cols p.size)
    (low : ∀ p : ℕ, p.Prime → b₀ ≤ p.size → Cheap P enc p) :
    D3.Frozen := by
  have valid : Valid (plan P enc).tree := by
    constructor
    · intro p hp
      by_cases e : p.size < b₀
      · obtain ⟨z,h,t⟩ := small p hp e
        exact ⟨_,recovered P enc h t⟩
      have h := (success P enc p (low p hp (by omega))).1
      by_contra! miss
      have no : (tree P enc p).good = ∅ := by
        ext z
        have hx := miss z
        change (tree P enc p).accept z ≠ true at hx
        simp [Tree.good,hx]
      simp [Tree.mass,no] at h
    · intro n c hc
      obtain ⟨z,h,l,t⟩ := accepted P enc hc
      have hn := safe n z h
      refine ⟨hn,by omega,?_⟩
      have b : 2 ≤ n.size := Nat.lt_size.mpr hn.two_le
      unfold cols at t
      unfold budget
      nlinarith [show 288*((n.size+16385)/16384) ≤ 288+144*n.size by omega]
  apply frozen_of_replay (plan P enc) valid (E:=b₀) (F:=b₀)
  · rintro b hb n rfl z _
    apply lt_of_le_of_lt (all_words P enc n z)
    have := (bounds (big.trans hb)).2.2.1
    unfold extra at this
    omega
  · rintro b hb p hp rfl
    exact pays P enc (big.trans hb) (low p hp hb)

end BitRace.Replay.Composite.Clock

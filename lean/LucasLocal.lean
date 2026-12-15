import LucasCut

/-! 允许按数据提前折返的局部前缀往返。只对走过的非驻留列收费。
    低位可以任意次变化，真正越过分界的状态才进入传递记录。 -/

namespace BitRace.EF.Criterion.LucasLocal

open Sweep LucasSweep LucasCut

variable {Q : Type} {w m H K N T t n s : ℕ}

/-- 在访问下一列之前决定是否转向。去程可写临时列，回程可再次更新。 -/
structure Policy (Q : Type) (w : ℕ) where
  stop : Q → Bool
  front : Rule Q w
  turn : Q → Q
  back : Rule Q w

abbrev Rows (w : ℕ) := List (Column w)

/-- 返回经过的列数、回程末状态和最终列。 -/
def visit (p : Policy Q w) (q : Q) : Rows w → ℕ × Q × Rows w
  | [] => (0,p.turn q,[])
  | c::cs =>
    if p.stop q then (0,p.turn q,c::cs) else
      let x := p.front q c
      let y := visit p x.1 cs
      let z := p.back y.2.1 x.2
      (y.1+1,z.1,z.2::y.2.2)

/-- 不提前折返时可精确重放原来的列规则。 -/
def full (g : Bool → Rule Q w) : Policy Q w where
  stop := fun _ => false
  turn := id
  front := g false
  back := fun q c =>
    let z := g true q (revCol c)
    (z.1,revCol z.2)

private theorem last (g : Rule Q w) (q : Q) (l : Rows w) (c : Column w) :
    walk g q (l++[c]) =
      let x := walk g q l
      let y := g x.1 c
      (y.1,x.2++[y.2]) := by
  induction l generalizing q with
  | nil => simp [walk]
  | cons a l ih => simp [walk,ih]

theorem full_eq (g : Bool → Rule Q w) (q : Q) (cs : Rows w) :
    visit (full g) q cs = (cs.length,both g q cs) := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    rw [visit,show (full g).stop q = false by rfl,ite_eq_right (by decide : ¬false=true)]
    simp only [ih]
    simp only [full,both,walk,Sweep.flip,List.map_cons,List.reverse_cons,last,
      List.map_append,List.map_nil,List.reverse_append,List.nil_append,List.reverse_nil,
      List.singleton_append,List.length_cons]

/-- 若高位发生变化，必已走过分界，且仅凭入口状态和旧高位便能重放新高位。 -/
theorem crosses (p : Policy Q w) (q : Q) (cs : Rows w) (m : ℕ)
    (ne : (visit p q cs).2.2.drop m ≠ cs.drop m) :
    m+1 ≤ (visit p q cs).1 ∧
      ∃ r, (visit p q cs).2.2.drop m = (visit p r (cs.drop m)).2.2 := by
  induction m generalizing q cs with
  | zero =>
    refine ⟨?_,q,rfl⟩
    cases cs with
    | nil => exact (ne rfl).elim
    | cons c cs =>
      cases h : p.stop q <;> simp [visit,h] at ne ⊢
  | succ m ih =>
    cases cs with
    | nil => exact (ne rfl).elim
    | cons c cs =>
      cases h : p.stop q with
      | true => simp [visit,h] at ne
      | false =>
        simp only [visit,h,Bool.false_eq_true,ite_false,List.drop_succ_cons] at ne ⊢
        obtain ⟨ha,hb⟩ := ih (p.front q c).1 cs ne
        exact ⟨Nat.succ_le_succ ha,hb⟩

/-- 每列四次完整读写。允许 H 个低位列免费驻留，帧尾和控制流也暂免计。 -/
def distance (w H m : ℕ) := 4*(w+1)*(m+1-H)

def run (p : Policy Q w) (H : ℕ) : List Q → Rows w → ℕ × Rows w
  | [], cs => (0,cs)
  | q::qs, cs =>
    let v := visit p q cs
    let y := run p H qs v.2.2
    (4*(w+1)*(v.1-H)+y.1,y.2)

def play (p : Policy Q w) : (t : ℕ) → (Fin t → Option Q) → Rows w → Rows w
  | 0, _, cs => cs
  | t+1, f, cs =>
    play p t (fun i => f i.succ) (match f 0 with
      | none => cs
      | some q => (visit p q cs).2.2)

private theorem idle (p : Policy Q w) (t : ℕ) (cs : Rows w) :
    play p t (fun _ => none) cs = cs := by
  induction t <;> simp_all [play]

theorem record (p : Policy Q w) (H m : ℕ) (qs : List Q) (cs : Rows w)
    (ht : (run p H qs cs).1 < (t+1)*distance w H m) :
    ∃ f, (run p H qs cs).2.drop m = play p t f (cs.drop m) := by
  induction qs generalizing cs t with
  | nil => exact ⟨fun _ => none,(idle _ _ _).symm⟩
  | cons q qs ih =>
    simp only [run] at ht ⊢
    by_cases he : (visit p q cs).2.2.drop m = cs.drop m
    · obtain ⟨f,hf⟩ := ih (t := t) (visit p q cs).2.2 (by omega)
      exact ⟨f,by rw [hf,he]⟩
    obtain ⟨hn,r,hr⟩ := crosses p q cs m he
    have charge : distance w H m ≤ 4*(w+1)*((visit p q cs).1-H) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hn _)
    rw [Nat.succ_mul t (distance w H m)] at ht
    cases t with
    | zero => simp only [zero_mul] at ht; omega
    | succ t =>
      obtain ⟨f,hf⟩ := ih (t := t) (visit p q cs).2.2 (by omega)
      refine ⟨Fin.cons (α := fun _ => Option Q) (some r) f,?_⟩
      rw [hf,hr]
      simp only [play,Fin.cons_zero,Fin.cons_succ]

def Reach (p : Policy Q w) (H T : ℕ) : RelationAt w :=
  fun l r => ∃ qs, (run p H qs l).1 ≤ T ∧ (run p H qs l).2 = r

theorem bound [Fintype Q] (p : Policy Q w) (hs : Fintype.card Q + 1 ≤ 2^s)
    (hm : H ≤ m) (T : ℕ) :
    Capacity (Reach p H T) m (2^(s*(T/distance w H m))) := by
  intro L src dst base low inj works
  have hd : 0 < distance w H m := by
    unfold distance
    exact Nat.mul_pos (by positivity) (by omega)
  choose qs paid done using works
  have ht (i : Fin L) : (run p H (qs i) (src i)).1 <
      (T/distance w H m+1)*distance w H m :=
    lt_of_le_of_lt (paid i) (by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hd)
  choose f hf using fun i => record p H m (qs i) (src i) (ht i)
  have fi : Function.Injective f := by
    intro i j he
    apply inj
    change (dst i).drop m = (dst j).drop m
    rw [← done i,← done j,hf,hf,low,low,he]
  have size : L ≤ (Fintype.card Q + 1)^(T/distance w H m) := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f fi
  rw [pow_mul]
  exact size.trans (Nat.pow_le_pow_left hs _)

private theorem paid {D I : ℕ} (h : I ≤ s*(T/D)) : I*D ≤ s*T := by
  have hh := Nat.mul_le_mul_right D h
  rw [Nat.mul_assoc] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

/-- 单次平方，允许每次按数据决定走多远且免费更换初态。 -/
theorem square [Fintype Q] {pad : ℕ} (p : Policy Q (bits K)) (d : Codec K)
    (hs : Fintype.card Q + 1 ≤ 2^s) (ho : Odd n) (hn : 1 < n)
    (hR : 4*n ≤ (2^K)^N) (hp : 2^(K*N-pad) ≤ n)
    (ok : Powers (Reach p H T) d N n 2) :
    ((K*(N/2)-pad)/2)*distance (bits K) H (N/2) ≤ s*T := by
  by_cases hm : H ≤ N/2
  · exact paid (bits_of_capacity (bound p hs hm T) d ho hn hR hp ok)
  · simp [distance,show N/2+1-H=0 by omega]

/-- 整个固定指数段只用一次传递论证，不相加各轮的最坏输入。 -/
theorem segment [Fintype Q] {e : ℕ} (p : Policy Q (bits K)) (d : Codec K)
    (hs : Fintype.card Q + 1 ≤ 2^s) (he : 2 ≤ e) (hm : 5 ≤ K*m)
    (hr : 4*n+4 = (2^K)^(m*e)) (ok : Powers (Reach p H T) d (m*e) n e) :
    (K*m-5)*distance (bits K) H m ≤ s*T := by
  by_cases hh : H ≤ m
  · have hb : (2^K)^m = 32*2^(K*m-5) := by
      rw [← pow_mul,show (32:ℕ) = 2^5 by decide,← pow_add,Nat.add_sub_of_le hm]
    have h := power_of_capacity (bound p hs hh T) d (by positivity) he hb hr ok
    rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
    exact paid h
  · simp [distance,show m+1-H=0 by omega]

/-- 任意奇模数，输出只在段尾交付。e 可以取 2^L。
    与特殊模数族相比，此式允许任意列数，位数下界较弱。 -/
theorem general_segment [Fintype Q] {e pad : ℕ} (p : Policy Q (bits K)) (d : Codec K)
    (hs : Fintype.card Q + 1 ≤ 2^s) (he : 2 ≤ e) (ho : Odd n) (hn : 1 < n)
    (hR : 4*n ≤ (2^K)^N) (hp : 2^(K*N-pad) ≤ n)
    (ok : Powers (Reach p H T) d N n e) :
    demand K N e pad * distance (bits K) H (N-N/e) ≤ s*T := by
  by_cases hm : H ≤ N-N/e
  · exact paid (exponent_bits (bound p hs hm T) d he ho hn hR hp ok)
  · simp [distance,show N-N/e+1-H=0 by omega]

theorem example_16384 :
    demand 16384 9 4 16385 = 4095 ∧ distance (bits 16384) 1 7 = 1376312 ∧
    demand 16384 9 8 16385 = 0 := by decide

end BitRace.EF.Criterion.LucasLocal

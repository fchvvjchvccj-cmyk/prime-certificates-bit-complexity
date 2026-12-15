import tools.e3.StrideInput

/-! 同一个有限表服务所有输入。时钟包含奇偶分流、读完整数、判定以及验证尾部。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

def Aligned (J : Tail S) (P : OddPlan (Front S)) :=
  P.K = program J ∧ (P.start = .inl (.inl .one) ∧ ∀ z, (P.tree 1).accept z = false) ∧
  ∀ n : ℕ, Odd n → 1 < n →
    ∃ y j, (y = true ↔ detects n) ∧ 0 < j ∧ j ≤ rounds n.size ∧
      P.tree n = timed (label n.size j) (outcome J n y)

theorem install (J : Tail S) : ∃ P : OddPlan (Front S), Aligned J P := by
  have selectTree (n : ℕ) : ∃ T : Tree,
      (n%2=1 → Runs (program J) (.inl (.inl .one)) n.bits.tail [] [] T) ∧ (n=1 → ∀ z, T.accept z = false) ∧
      (Odd n → 1 < n → ∃ y j, (y = true ↔ detects n) ∧ 0 < j ∧ j ≤ rounds n.size ∧
        T = timed (label n.size j) (outcome J n y)) := by
    by_cases ho : Odd n
    · by_cases big : 1 < n
      · obtain ⟨y,j,eq,pos,le,exec⟩ := route J ho big
        exact ⟨_,fun _ => exec,fun eq => (big.ne eq.symm).elim,fun _ _ => ⟨y,j,eq,pos,le,rfl⟩⟩
      · have : n=1 := by have := ho.pos;omega
        subst n
        exact ⟨.tick (.tick (.halt false)),fun _ => .putA rfl (.read rfl (.halt rfl)),
          fun _ _ => rfl,fun _ lt => (lt.ne rfl).elim⟩
    · exact ⟨.halt false,fun h => (ho (Nat.odd_iff.mpr h)).elim,fun _ _ => rfl,fun h => (ho h).elim⟩
  choose T spec using selectTree
  exact ⟨⟨program J,.inl (.inl .one),T,fun n => (spec n).1⟩,rfl,⟨rfl,(spec 1).2.1 rfl⟩,fun n => (spec n).2.2⟩

theorem finite_front [Fintype S] : Nonempty (Fintype (Front S ⊕ OddPlan.Extra)) :=
  ⟨inferInstance⟩

theorem accept_ticks (k : ℕ) (tree : Tree) (z : Bits) :
    (timed k tree).accept z = tree.accept z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [timed_succ,Tree.accept,ih]

variable {J : Tail S} {P : OddPlan (Front S)}

theorem pass (hP : Aligned J P) (hn : Odd n) (big : 1 < n) (miss : ¬ detects n) :
    ∃ j, 0 < j ∧ j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.tree n).accept z = (J.tree n).accept z ∧
      (P.plan.tree n).time z = (J.tree n).time z + label n.size j + 1 := by
  obtain ⟨y,j,e,lo,hi,eq⟩ := hP.2.2 n hn big
  have no := Bool.eq_false_iff.mpr (mt e.mp miss)
  refine ⟨j,lo,hi,fun z => ?_⟩
  simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,no,outcome,
    Bool.false_eq_true,ite_false,Tree.accept,Tree.time,timed_time,accept_ticks,and_self]

theorem prime_word (hP : Aligned J P) (hp : n.Prime) (hn : Odd n) (z : Bits) :
    (P.plan.tree n).accept z = (J.tree n).accept z := by
  obtain ⟨_,_,_,a⟩ := pass hP hn hp.one_lt (fun h => safe h hp)
  exact (a z).1

theorem full_budget (hb : 131072 ≤ b) (le : j ≤ rounds b) :
    2048*(label b j+3) ≤ b^2 := by
  have size := Nat.lt_size.mpr (show 2^17 ≤ b by omega)
  have lo := Nat.lt_size.mp (by omega : b.size-1 < b.size)
  have bound := (scale (by omega : 17 ≤ b.size-1)).1
  unfold rounds at le
  have high : 2048*(10+12*j) ≤ b := by omega
  have a : Sweep.cost 2 (b-1) ≤ 12*b := by unfold Sweep.cost;omega
  have cap : label b j+3 ≤ (10+12*j)*b := by
    unfold label bill
    have := Nat.mul_le_mul_left j a
    rw [add_mul,mul_comm 12 j,mul_assoc j]
    omega
  rw [sq]
  exact (Nat.mul_le_mul_left _ cap).trans (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ high)

theorem rejects (hP : Aligned J P) (hn : Odd n) (large : 131072 ≤ n.size) (hit : detects n) :
    ∃ j, 0 < j ∧ j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.tree n).accept z = false ∧ (P.plan.tree n).time z+1 = label n.size j+3 ∧
      2048*((P.plan.tree n).time z+1) ≤ n.size^2 ∧ (P.plan.tree n).time z+1 < CM.V n.size := by
  have gt := Nat.lt_size.mp (show 1 < n.size by omega)
  obtain ⟨y,j,e,lo,hi,eq⟩ := hP.2.2 n hn (by omega)
  have lim := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  have fee := full_budget large hi
  refine ⟨j,lo,hi,fun z => ?_⟩
  simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,e.mpr hit,outcome,
    Tree.accept,Tree.time,timed_time,accept_ticks,Bool.false_and,true_and]
  omega

end BitRace.Replay.Composite.Stride

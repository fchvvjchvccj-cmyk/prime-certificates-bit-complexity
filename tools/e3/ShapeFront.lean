import tools.e3.ShapeRead

/-! 抽样之前的固定控制表，保留每个素数上的完整字。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

abbrev NewFront (S : Type) := (Port ⊕ Unit) ⊕ Sieve (Unit ⊕ S)

def system (J : Tail S) : NewFront S → Cmd (NewFront S) :=
  reader (jump (Early.choose J.q)) (attach (Early.choose J.q) (SingleLate.Wheel.back J.P))

theorem launch_tail (J : Tail S) (hn : Odd n) (big : 1 < n) :
    ∃ y j, (y = true ↔ hit n) ∧ Schedule n y j ∧ j ≤ rounds n.size ∧
      Runs (system J) (.inl (.inl .one)) n.bits.tail [] []
        (timed (ticks n.size j) (outcome J n y)) := by
  obtain ⟨y,j,eq,le,r⟩ := schedule hn big
  refine ⟨y,j,eq,r,le,?_⟩
  apply launch (Early.choose J.q) hn big r
  cases y with
  | true => exact .halt rfl
  | false => exact SingleLate.Wheel.keep (J.run n hn big)

def Installed (J : Tail S) (P : OddPlan (NewFront S)) :=
  P.K = system J ∧ (P.start = .inl (.inl .one) ∧ ∀ z, (P.tree 1).accept z = false) ∧
  ∀ n : ℕ, Odd n → 1 < n →
    ∃ y j, (y = true ↔ hit n) ∧ Schedule n y j ∧ j ≤ rounds n.size ∧
      P.tree n = timed (ticks n.size j) (outcome J n y)

theorem insert_guard (J : Tail S) : ∃ P : OddPlan (NewFront S), Installed J P := by
  have selectTree (n : ℕ) : ∃ T : Tree,
      (n%2=1 → Runs (system J) (.inl (.inl .one)) n.bits.tail [] [] T) ∧ (n=1 → ∀ z, T.accept z = false) ∧
      (Odd n → 1 < n → ∃ y j, (y = true ↔ hit n) ∧ Schedule n y j ∧ j ≤ rounds n.size ∧
        T = timed (ticks n.size j) (outcome J n y)) := by
    by_cases ho : Odd n
    · by_cases big : 1 < n
      · obtain ⟨y,j,eq,pos,le,exec⟩ := launch_tail J ho big
        exact ⟨_,fun _ => exec,fun eq => (big.ne eq.symm).elim,fun _ _ => ⟨y,j,eq,pos,le,rfl⟩⟩
      · have : n=1 := by have := ho.pos;omega
        subst n
        exact ⟨.tick (.tick (.halt false)),fun _ => .putA rfl (.read rfl (.halt rfl)),
          fun _ _ => rfl,fun _ lt => (lt.ne rfl).elim⟩
    · exact ⟨.halt false,fun h => (ho (Nat.odd_iff.mpr h)).elim,fun _ _ => rfl,fun h => (ho h).elim⟩
  choose T spec using selectTree
  exact ⟨⟨system J,.inl (.inl .one),T,fun n => (spec n).1⟩,rfl,⟨rfl,(spec 1).2.1 rfl⟩,fun n => (spec n).2.2⟩

theorem fixed_table [Fintype S] : Nonempty (Fintype (NewFront S ⊕ OddPlan.Extra)) :=
  ⟨inferInstance⟩

theorem copy_ticks (k : ℕ) (tree : Tree) (z : Bits) :
    (timed k tree).accept z = tree.accept z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [timed_succ,Tree.accept,ih]

variable {J : Tail S} {P : OddPlan (NewFront S)}

theorem fallback (hP : Installed J P) (hn : Odd n) (big : 1 < n) (miss : ¬ hit n) :
    ∃ j, Schedule n false j ∧ j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.tree n).accept z = (J.tree n).accept z ∧
      (P.plan.tree n).time z = (J.tree n).time z + ticks n.size j + 1 := by
  obtain ⟨y,j,e,lo,hi,eq⟩ := hP.2.2 n hn big
  have no := Bool.eq_false_iff.mpr (mt e.mp miss)
  refine ⟨j,no ▸ lo,hi,fun z => ?_⟩
  simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,no,outcome,
    Bool.false_eq_true,ite_false,Tree.accept,Tree.time,timed_time,copy_ticks,and_self]

theorem unchanged (hP : Installed J P) (hp : n.Prime) (hn : Odd n) (z : Bits) :
    (P.plan.tree n).accept z = (J.tree n).accept z := by
  obtain ⟨_,_,_,a⟩ := fallback hP hn hp.one_lt (fun h => sound_hit hp.one_lt h hp)
  exact (a z).1


theorem bounded (hb : 131072 ≤ b) (le : j ≤ rounds b) :
    2048*(ticks b j+3) ≤ b^2 := by
  have := full_budget hb le
  unfold ticks label at *
  split_ifs <;> omega

theorem refuses (hP : Installed J P) (hn : Odd n) (large : 131072 ≤ n.size) (yes : hit n) :
    ∃ j, Schedule n true j ∧ j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.tree n).accept z = false ∧ (P.plan.tree n).time z+1 = ticks n.size j+3 ∧
      2048*((P.plan.tree n).time z+1) ≤ n.size^2 ∧ (P.plan.tree n).time z+1 < CM.V n.size := by
  have gt := Nat.lt_size.mp (show 1 < n.size by omega)
  obtain ⟨y,j,e,lo,hi,eq⟩ := hP.2.2 n hn (by omega)
  have lim := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  have fee := bounded large hi
  refine ⟨j,(e.mpr yes) ▸ lo,hi,fun z => ?_⟩
  simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,e.mpr yes,outcome,
    Tree.accept,Tree.time,timed_time,copy_ticks,Bool.false_and,true_and]
  omega

end BitRace.Replay.Composite.ShapeTest

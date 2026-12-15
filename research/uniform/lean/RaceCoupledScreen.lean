import RaceCoupledBudget

/-! 仅看生成器的结果位。一般路径同意的值可能是真，也可能是假。 -/
namespace BitRace.Coupled
open Polynomial
variable {K : Type} [Field K] [DecidableEq K] {D t : ℕ} {s y : Finset K}

/-- y 为廉价成功集。路径按固定时钟截断，超时一概算否。 -/
inductive Screen (K : Type) [Field K] (D : ℕ) (y : Finset K) : ℕ → Finset K → Prop
  | yes {t : ℕ} {s : Finset K} (all : s ⊆ y) : Screen K D y t s
  | no {t : ℕ} {s : Finset K} (none : Disjoint s y) : Screen K D y t s
  | step {t : ℕ} {s a : Finset K} (f : K[X]) (nf : f ≠ 0) (deg : f.natDegree ≤ D)
      (escape : ∀ x ∈ s, x ∉ a → f.eval x = 0)
      (next : Screen K D y t a) : Screen K D y (t+1) s

theorem minority (path : Screen K D y t s) :
    (s ∩ y).card ≤ t*D ∨ (s \ y).card ≤ t*D := by
  induction path with
  | yes all => right;rw [Finset.sdiff_eq_empty_iff_subset.mpr all];simp
  | no none => left;rw [Finset.disjoint_iff_inter_eq_empty.mp none];simp
  | @step t s a f nf deg escape _ ih =>
    have h : (s \ a).card ≤ D := (zeros f nf (fun x hx =>
      (Finset.mem_sdiff.mp hx).elim (escape x))).trans deg
    rw [Nat.succ_mul]
    rcases ih with l|r
    · left
      have sub : s ∩ y ⊆ (a ∩ y) ∪ (s \ a) := by intro x;simp;tauto
      exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add l h))
    · right
      have sub : s \ y ⊆ (a \ y) ∪ (s \ a) := by intro x;simp;tauto
      exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add r h))

theorem selfCheck (s : Finset K) (g : K → ℕ) (ok : K → Bool) {b : ℕ}
    (bits : s.card = 2^b) (base : ∀ i ∈ s, 1 ≤ g i)
    (pay : ∑ i ∈ s, g i < CM.U b * (s.filter fun i => ok i).card)
    (miss : 2^b < CM.U b*(s.filter fun i => ok i=false).card)
    (path : Screen K D (s.filter fun i => ok i ∧ g i ≤ CM.U b) t s) :
    2^b < CM.U b*(t*D) := by
  have h := uniform s g ok (CM.U b) 1 base le_rfl pay
  rw [bits,Nat.add_sub_cancel] at h
  rcases minority path with l|r
  · rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at l
    exact h.trans_le (Nat.mul_le_mul_left _ l)
  · apply miss.trans_le
    apply Nat.mul_le_mul_left
    apply le_trans _ r
    apply Finset.card_le_card
    intro i hi
    obtain ⟨a,c⟩ := Finset.mem_filter.mp hi
    simp [a,c]

/-- 若最大期限超过 B，所有未结束及过贵成功路径都完整支付 B。 -/
theorem early {A X B q r : ℚ} (paid : B*(q-r) ≤ X) (goal : A+X < B*q) :
    A < B*r := by linarith

/-- 定长完整往返的最大层数。 -/
theorem rounds {b W j : ℕ} (width : 9*b ≤ W)
    (earlyTime : 5*(4*W*j)<2*b^2) : 90*j<b := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2*b)
  nlinarith [Nat.mul_le_mul_right j width]

end BitRace.Coupled

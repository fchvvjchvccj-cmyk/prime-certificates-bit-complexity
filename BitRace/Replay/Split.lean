import BitRace.Speed

/-! Three independent proof obligations for F. The shared bounds are functions
of the input, so the split also covers nonuniform success probabilities. -/

namespace BitRace.Replay

def successMass (M : Machines) (p : ℕ) := (M.ok p).sum weight

def successWork (M : Machines) (p : ℕ) :=
  (M.ok p).sum (fun z => weight z * (M.g p z : ℚ))

def failureWork (M : Machines) (p : ℕ) :=
  ((M.Z p).filter (fun z => ¬ (M.out p z).1 = true)).sum
    (fun z => weight z * (M.g p z : ℚ))

/-- Minimum success probability, upper conditional mean on success, upper
*unconditional* contribution of failed leaves in a single attempt. -/
structure Bounds where
  rate : ℕ → ℚ
  success : ℕ → ℚ
  failure : ℕ → ℚ

def EventuallyPrime (A : ℕ → Prop) : Prop :=
  ∃ m, ∀ p : ℕ, p.Prime → m ≤ p.size → A p

def F1 (P : EF.Candidate) (B : Bounds) :=
  EventuallyPrime fun p => B.rate p ≤ successMass P.M p

def F2 (P : EF.Candidate) (B : Bounds) :=
  EventuallyPrime fun p => successWork P.M p ≤ successMass P.M p * B.success p

def F3 (P : EF.Candidate) (B : Bounds) :=
  EventuallyPrime fun p => failureWork P.M p ≤ B.failure p

def Balanced (B : Bounds) :=
  EventuallyPrime fun p => 0 < B.rate p ∧ B.success p < CM.U p.size ∧
    B.failure p < B.rate p * ((CM.U p.size : ℚ) - B.success p)

theorem cost_split (M : Machines) (p : ℕ) :
    successWork M p + failureWork M p =
      (M.Z p).sum (fun z => weight z * (M.g p z : ℚ)) :=
  Finset.sum_filter_add_sum_filter_not _ _ _

theorem failure_nonneg (M : Machines) (p : ℕ) : 0 ≤ failureWork M p :=
  Finset.sum_nonneg fun z _ => mul_nonneg (EF.weight_pos z).le (Nat.cast_nonneg _)

theorem G_lt_iff (P : EF.Candidate) {p : ℕ} (hp : p.Prime) :
    P.M.G p < (CM.U p.size : ℚ) ↔
      successWork P.M p + failureWork P.M p < (CM.U p.size : ℚ) * successMass P.M p := by
  unfold Machines.G
  rw [div_lt_iff₀ (EF.success_pos P hp), cost_split]
  rfl

theorem generatorJob_of_parts (P : EF.Candidate) (B : Bounds) (bal : Balanced B)
    (h1 : F1 P B) (h2 : F2 P B) (h3 : F3 P B) : EF.GeneratorJob P := by
  obtain ⟨a, ha⟩ := bal
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  obtain ⟨k, hk⟩ := h3
  refine ⟨max (max a i) (max j k), fun b hb => (EF.generateAt_iff P b).mpr ?_⟩
  apply (Integration.generatorBound_iff P.M b).mpr
  intro p hp hs
  subst b
  apply (G_lt_iff P hp).mpr
  obtain ⟨_, lt, room⟩ := ha p hp (by omega)
  have margin := mul_le_mul_of_nonneg_right (hi p hp (by omega)) (sub_nonneg.mpr lt.le)
  linarith only [margin, room, hj p hp (by omega), hk p hp (by omega)]

/-- The exact choice of bounds proves necessity, without claiming that the
true means or probabilities are easy to compute. -/
def exactBounds (M : Machines) : Bounds where
  rate := successMass M
  success := fun p => successWork M p / successMass M p
  failure := failureWork M

theorem generatorJob_iff_parts (P : EF.Candidate) :
    EF.GeneratorJob P ↔ ∃ B : Bounds, Balanced B ∧ F1 P B ∧ F2 P B ∧ F3 P B := by
  constructor
  · rintro ⟨m, h⟩
    have pos (p : ℕ) (hp : p.Prime) : 0 < successMass P.M p := EF.success_pos P hp
    have eq (p : ℕ) (hp : p.Prime) :
        successMass P.M p * (exactBounds P.M).success p = successWork P.M p :=
      mul_div_cancel₀ _ (pos p hp).ne'
    refine ⟨exactBounds P.M, ⟨m, ?_⟩, ⟨m, fun _ _ _ => le_rfl⟩,
      ⟨m, fun p hp _ => (eq p hp).symm.le⟩, ⟨m, fun _ _ _ => le_rfl⟩⟩
    intro p hp hs
    have win := (G_lt_iff P hp).mp ((Integration.generatorBound_iff P.M p.size).mp
      ((EF.generateAt_iff P p.size).mp (h p.size hs)) p hp rfl)
    refine ⟨pos p hp, (div_lt_iff₀ (pos p hp)).mpr ?_, ?_⟩
    · linarith only [win, failure_nonneg P.M p]
    · change failureWork P.M p < successMass P.M p * _
      rw [mul_sub, eq p hp]
      linarith only [win]
  · rintro ⟨B, bal, h1, h2, h3⟩
    exact generatorJob_of_parts P B bal h1 h2 h3

theorem frozen_iff_parts :
    D3.Frozen ↔ ∃ (P : EF.Candidate) (B : Bounds),
      EF.VerifierJob P ∧ Balanced B ∧ F1 P B ∧ F2 P B ∧ F3 P B := by
  rw [EF.frozen_iff_jobs]
  constructor
  · rintro ⟨P, he, hf⟩
    obtain ⟨B, h⟩ := (generatorJob_iff_parts P).mp hf
    exact ⟨P, B, he, h⟩
  · rintro ⟨P, B, he, h⟩
    exact ⟨P, he, (generatorJob_iff_parts P).mpr ⟨B, h⟩⟩

end BitRace.Replay

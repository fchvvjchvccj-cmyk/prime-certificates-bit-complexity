import BitRace.Replay.FallbackFuel

/-! Keep the replay verifier and its clocks intact. Replace only the generator,
its declared leaves, its output function and its first-halt clock. -/
namespace BitRace.Replay.Fallback.Scheme

variable {S : Type} {k h : ℕ} (D : Scheme S)
  (e : Label S ≃ Fin (k+1)) (v : Addr S ≃ Fin (h+1))

def pair : Machines :=
  { D.plan.machine v with
    k := k
    gen := code e D.K
    Z := OneBit.Z
    out := fun n _ => D.output n
    g := fun n _ => D.cost n }

theorem output_iff (n : ℕ) : (D.output n).1 = true ↔ n.Prime := by
  rw [D.cover]
  simp [output]

theorem success_leaves {n : ℕ} (hp : n.Prime) : (D.pair e v).ok n = {[]} := by
  change (OneBit.Z n).filter (fun _ => (D.output n).1 = true) = _
  simp [OneBit.Z, (D.output_iff n).mpr hp]

theorem generator (entry : e (enter none D.q) = 0) : GeneratorCorrect (D.pair e v) := by
  intro n
  refine ⟨OneBit.weight_sum n, OneBit.leaves_incomparable n, ?_, ?_, ?_⟩
  · intro z hz
    rw [(OneBit.mem_Z (n := n)).mp hz]
    have ht := D.cost_pos n
    exact ⟨(D.fuel e entry n (D.cost n)).trans (ite_eq_left le_rfl),
      (D.fuel e entry n (D.cost n - 1)).trans (ite_eq_right (by omega))⟩
  · intro hp
    rw [D.success_leaves e v hp]
    exact Finset.singleton_nonempty _
  · intro z hz
    have hp := (D.output_iff n).mp (Finset.mem_filter.mp hz).2
    change 0 < [!D.left n].length ∧ [!D.left n].length ≤ budget n.size ∧
      (D.tree n).accept [!D.left n] = true
    refine ⟨by simp, by simp [budget]; omega, ?_⟩
    have hc := (D.cover n).mp hp
    rw [D.accept]
    cases hleft : D.left n <;> simp_all

theorem verifier (start : v (active D.q) = 0) : VerifierCorrect (D.pair e v) :=
  D.plan.verifierCorrect v start D.valid

def candidate (entry : e (enter none D.q) = 0) (start : v (active D.q) = 0) : EF.Candidate :=
  ⟨D.pair e v, D.generator e v entry, D.verifier e v start⟩

/-- F1 and F3 are discharged for *every* prime, even below the threshold. -/
theorem probability_one {p : ℕ} (hp : p.Prime) :
    successMass (D.pair e v) p = 1 ∧ failureWork (D.pair e v) p = 0 := by
  constructor
  · rw [successMass, D.success_leaves e v hp, Finset.sum_singleton]
    exact OneBit.weight_nil
  · have ht := (D.output_iff p).mpr hp
    simp [failureWork, pair, ht]

theorem expected {p : ℕ} (hp : p.Prime) : (D.pair e v).G p = (D.cost p : ℚ) := by
  have rate := (D.probability_one e v hp).1
  unfold successMass at rate
  rw [Machines.G, rate, div_one]
  change (OneBit.Z p).sum (fun z => weight z * (D.cost p : ℚ)) = _
  rw [OneBit.Z, Finset.sum_singleton, show weight [] = 1 from OneBit.weight_nil, one_mul]

/-- E can be proved using the original replay candidate. The two verifier
jobs are definitionally identical, including budget and malformed strings. -/
theorem verifier_unchanged (entry : e (enter none D.q) = 0) (start : v (active D.q) = 0) :
    EF.VerifierJob (D.candidate e v entry start) ↔
      EF.VerifierJob (D.plan.candidate v start D.valid) := Iff.rfl

end BitRace.Replay.Fallback.Scheme

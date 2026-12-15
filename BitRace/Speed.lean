import BitRace.EF.VerifierSplit
import BitRace.EF.OneBit

/-! End-to-end test of the two jobs against the original Goldbach goal. -/
namespace BitRace.EF

/-- Every accepted certificate must fit the strict instruction budget after
reading both tapes, even if the static length budget would allow a longer one. -/
theorem accepted_length_lt {P : Candidate} {b n : ℕ} {c : Bits}
    (he : VerifyAt P.M b) (hs : n.size = b) (ha : (P.M.ans n c).1 = true) :
    b + c.length + 3 < CM.V b := by
  have hb := ((P.verifier n c).2.2 ha).2.2
  have ht := (Integration.verifierBound_iff P.M b).mp ((verifyAt_iff P b).mp he)
    n c hs (hs ▸ hb)
  have hl := accepted_read_cost P.verifier ha
  omega

/-- A necessary test for randomized generation, even with free arithmetic. -/
theorem weighted_io_lt {P : Candidate} {b p : ℕ} (hf : GenerateAt P.M b)
    (hp : p.Prime) (hs : p.size = b) :
    (P.M.Z p).sum (fun z => weight z * ((z.length + (P.M.out p z).2.length + 1 : ℕ) : ℚ)) <
      (CM.U b : ℚ) * (P.M.ok p).sum weight := by
  have h := (Integration.generatorBound_iff P.M b).mp ((generateAt_iff P b).mp hf)
    p hp hs
  unfold Machines.G at h
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) ((div_lt_iff₀ (success_pos P hp)).mp h)
  intro z hz
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (generator_io_cost P.generator hz))
    (weight_pos z).le

/-- Each attempt costs at least one step, so the success mass cannot be arbitrarily small. -/
theorem success_mass_floor {P : Candidate} {b p : ℕ} (hf : GenerateAt P.M b)
    (hp : p.Prime) (hs : p.size = b) :
    1 < (CM.U b : ℚ) * (P.M.ok p).sum weight := by
  refine lt_of_le_of_lt ?_ (weighted_io_lt (P := P) hf hp hs)
  calc
    (1 : ℚ) = (P.M.Z p).sum weight := (P.generator p).1.symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      exact le_mul_of_one_le_right (weight_pos z).le
        (by exact_mod_cast (show 1 ≤ z.length + (P.M.out p z).2.length + 1 by omega))

/-- The jobs can use different starting lengths. The pair is shared. -/
theorem target_of_jobs {P : Candidate} {e f : ℕ}
    (he : ∀ b ≥ e, VerifyAt P.M b) (hf : ∀ b ≥ f, GenerateAt P.M b) :
    MeetsTarget P.M (max 65 (max e f)) := by
  apply (Integration.target_iff_speed (le_max_left _ _) P.generator P.verifier).mpr
  intro b hb
  exact ⟨(generateAt_iff P b).mp (hf b (by omega)),
    (verifyAt_iff P b).mp (he b (by omega))⟩

theorem frozen_of_jobs {P : Candidate} (he : VerifierJob P) (hf : GeneratorJob P) :
    D3.Frozen := by
  obtain ⟨e, he⟩ := he
  obtain ⟨f, hf⟩ := hf
  let M := P.M
  exact ⟨M.k, M.h, M.gen, M.ver, max 65 (max e f), M.Z, M.out, M.g, M.ans, M.v,
    target_of_jobs (P := P) he hf⟩

/-- Splitting the general race into two jobs loses no solutions. -/
theorem frozen_iff_jobs :
    D3.Frozen ↔ ∃ P : Candidate, VerifierJob P ∧ GeneratorJob P := by
  constructor
  · intro h
    obtain ⟨M, b₀, _, hg, hv, hs⟩ := Integration.frozen_iff_minima.mp h
    let P : Candidate := ⟨M, hg, hv⟩
    refine ⟨P, ⟨b₀, fun b hb => (verifyAt_iff P b).mpr ?_⟩,
      ⟨b₀, fun b hb => (generateAt_iff P b).mpr ?_⟩⟩
    · exact (Integration.verifierBound_iff M b).mpr (hs b hb).2
    · exact (Integration.generatorBound_iff M b).mpr (hs b hb).1
  · rintro ⟨P, he, hf⟩
    exact frozen_of_jobs he hf

/-- 把核验的三类耗时与制证期望接回冻结原题，四份证明共享同一候选。 -/
theorem frozen_iff_verifier_cases :
    D3.Frozen ↔ ∃ P : Candidate,
      AcceptedJob P ∧ PrimeRejectJob P ∧ NonprimeJob P ∧ GeneratorJob P := by
  rw [frozen_iff_jobs]
  exact exists_congr fun P => by rw [verifierJob_iff_cases, and_assoc, and_assoc]

end BitRace.EF

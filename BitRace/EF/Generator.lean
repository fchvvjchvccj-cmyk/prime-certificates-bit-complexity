import BitRace.EF.Shared

namespace BitRace.EF

theorem weight_pos (z : Bits) : 0 < weight z := by
  unfold weight
  positivity

/-- D provides positive success probability for each prime. -/
theorem success_pos (P : Candidate) {p : ℕ} (hp : p.Prime) :
    0 < (P.M.ok p).sum weight :=
  Finset.sum_pos (fun z _ => weight_pos z) ((P.generator p).2.2.2.1 hp)

/-- F is equivalent to a division-free inequality with arbitrary sufficient fuel.
The comparison still charges every leaf, including unsuccessful ones. -/
theorem generateAt_iff (P : Candidate) (b : ℕ) :
    GenerateAt P.M b ↔ GeneratorBound P.M b := by
  rw [Integration.generatorBound_iff]
  constructor
  · intro h p hp hs
    obtain ⟨T, ht, hcost⟩ := h p hp hs
    unfold Machines.G
    apply (div_lt_iff₀ (success_pos P hp)).mpr
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) hcost
    intro z hz
    obtain ⟨_, hr⟩ := ht z hz
    apply mul_le_mul_of_nonneg_left _ (weight_pos z).le
    apply Nat.cast_le.mpr
    rw [← (Integration.first_times P.generator P.verifier).1 p z hz]
    exact (firstTime_spec hr).2.1
  · intro h p hp hs
    refine ⟨P.M.g p, fun z hz => ⟨_, ((P.generator p).2.2.1 z hz).1⟩, ?_⟩
    exact (div_lt_iff₀ (success_pos P hp)).mp (h p hp hs)

end BitRace.EF

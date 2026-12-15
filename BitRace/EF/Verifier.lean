import BitRace.EF.Shared

namespace BitRace.EF

/-- E is unchanged when a sufficiently small fuel bound replaces the exact first time. -/
theorem verifyAt_iff (P : Candidate) (b : ℕ) :
    VerifyAt P.M b ↔ VerifierBound P.M b := by
  rw [Integration.verifierBound_iff]
  constructor
  · intro h n c hs hl
    obtain ⟨t, ht, _, hr⟩ := h n c hs hl
    rw [← (Integration.first_times P.generator P.verifier).2 n c]
    exact lt_of_le_of_lt (firstTime_spec hr).2.1 ht
  · intro h n c hs hl
    exact ⟨P.M.v n c, h n c hs hl, _, (P.verifier n c).1⟩

end BitRace.EF

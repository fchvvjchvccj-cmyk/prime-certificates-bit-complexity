import BitRace.Generator
import BitRace.Replay.BufferBound
import BitRace.Replay.VerifierSaving
import BitRace.Replay.SharpCM

/-! End-to-end handoff for fixed additive errors. E and F still have
to concern the same candidate. No multiplicative error is allowed. -/
namespace BitRace.StackSaving

/-- An equivalent formulation using one common threshold and one natural
constant. This applies to every certificate scheme, not just replay. -/
theorem frozen_iff_constant :
    D3.Frozen ↔ ∃ (P : EF.Candidate) (m C : ℕ), ∀ b ≥ m,
      (∀ p : ℕ, p.Prime → p.size = b → P.M.G p ≤ (CM.U b : ℚ) + C) ∧
      (∀ (n : ℕ) (w : Bits), n.size = b → w.length ≤ budget b →
        P.M.v n w ≤ CM.V b + C) := by
  constructor
  · intro h
    obtain ⟨M, m, _, hg, hv, win⟩ := Integration.frozen_iff_minima.mp h
    refine ⟨⟨M, hg, hv⟩, m, 0, fun b hb => ?_⟩
    exact ⟨fun p hp hs => by simpa using ((win b hb).1 p hp hs).le,
      fun n w hs hw => ((win b hb).2 n w hs hw).le⟩
  · rintro ⟨P, m, C, win⟩
    exact frozen_iff_fixed_slack.mpr ⟨P, C, C,
      ⟨m, fun n hn c hc => (win n.size hn).2 n c rfl hc⟩,
      ⟨m, fun p hp hs => (win p.size hs).1 p hp rfl⟩⟩

/-- Convenient smooth sufficient test. The integer error does not need
to be small. A single new fixed pair is constructed by the preceding lemmas. -/
theorem frozen_of_envelopes (P : EF.Candidate) {m C : ℕ}
    (gen : ∀ p : ℕ, p.Prime → m ≤ p.size →
      3 * P.M.G p ≤ (CM.genEnvelope p.size : ℚ) + C)
    (ver : ∀ (n : ℕ) (w : Bits), m ≤ n.size → w.length ≤ budget n.size →
      3 * P.M.v n w ≤ CM.verEnvelope n.size + C) : D3.Frozen := by
  apply frozen_iff_fixed_slack.mpr
  refine ⟨P, 8876+C, 9314+C, ⟨m, ?_⟩, ⟨m, ?_⟩⟩
  · intro n hn w hw
    have := ver n w hn hw
    have := (CM.envelope_le n.size).2
    omega
  · intro p hp hs
    have hu : (CM.genEnvelope p.size : ℚ) ≤ 3 * CM.U p.size + 9314 := by
      exact_mod_cast (CM.envelope_le p.size).1
    push_cast
    linarith only [gen p hp hs, hu, Nat.cast_nonneg (α := ℚ) C]

/-- Practical F-only rule using F1/F2/F3 style bounds with a weak balance
test. The original verifier, answer, verifier clock and certificates remain. -/
theorem generator_of_weak_parts (P : EF.Candidate) (B : Replay.Bounds) (C : ℕ)
    (balance : Replay.EventuallyPrime fun p => 0 < B.rate p ∧
      B.success p ≤ (CM.U p.size : ℚ) + C ∧
      B.failure p ≤ B.rate p * ((CM.U p.size : ℚ) + C - B.success p))
    (h1 : Replay.F1 P B) (h2 : Replay.F2 P B) (h3 : Replay.F3 P B) :
    ∃ D : EF.Candidate, Preserved P D ∧ EF.GeneratorJob D := by
  obtain ⟨a, ha⟩ := balance
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  obtain ⟨k, hk⟩ := h3
  apply strict_of_weak P (c := C)
  refine ⟨max (max a i) (max j k), fun p hp hs => ?_⟩
  obtain ⟨_, bound, room⟩ := ha p hp (by omega)
  have le := mul_le_mul_of_nonneg_right (hi p hp (by omega)) (sub_nonneg.mpr bound)
  unfold Machines.G
  apply (div_le_iff₀ (EF.success_pos P hp)).mpr
  rw [← Replay.cost_split]
  change _ ≤ _ * Replay.successMass P.M p
  linarith only [le, room, hj p hp (by omega), hk p hp (by omega)]

end BitRace.StackSaving

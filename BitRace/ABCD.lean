import BitRace.Integration
import BitRace.MillerLower

/-! A–D for L-prime-certificates-faster-uniform-bit-race.

The general equivalence retains the same programs, leaf sets and first-halt times.
The single inequality for a one-bit certificate applies only to that construction.
-/

namespace BitRace.Integration

/-- The local and D3 formulations of Miller's cost agree definitionally. -/
theorem millerWitnessD3 : D3.MillerWitness :=
  BitRace.millerWitness

/-- B and C turn F alone into the Miller comparison at the same bit length. -/
theorem miller_of_generator {M : Machines} {b : ℕ} (hb : 65 ≤ b)
    (hf : GeneratorBound M b) :
    ∃ p : ℕ, p.Prime ∧ p.size = b ∧
      ∀ r : ℕ, r.Prime → r.size = b → M.G r < (miller p : ℚ) :=
  millerComparison_of_bounds hb (affordablePath hb) hf

/-- A makes both clocks canonical on the domains required by D. -/
theorem first_times {M : Machines} (hg : GeneratorCorrect M) (hv : VerifierCorrect M) :
    (∀ n, ∀ z ∈ M.Z n, firstTime M.gen true n z = M.g n z) ∧
    ∀ n c, firstTime M.ver false n c = M.v n c := by
  constructor
  · intro n z hz
    obtain ⟨runGen, prev⟩ := (hg n).2.2.1 z hz
    obtain ⟨_, _, atTime, before, _⟩ := firstTime_spec runGen
    exact (first_halt_unique atTime before runGen prev).1
  · intro n c
    obtain ⟨runVer, prev, _⟩ := hv n c
    obtain ⟨_, _, atTime, before, _⟩ := firstTime_spec runVer
    exact (first_halt_unique atTime before runVer prev).1

/-- For any correct pair, only E and F remain. The threshold and pair do not change. -/
theorem target_iff_speed {M : Machines} {b₀ : ℕ} (h₀ : 65 ≤ b₀)
    (hg : GeneratorCorrect M) (hv : VerifierCorrect M) :
    MeetsTarget M b₀ ↔ ∀ b ≥ b₀, GeneratorBound M b ∧ VerifierBound M b := by
  constructor
  · intro h b hb
    have races := (h.2.2.2 b hb).2.2
    exact ⟨fun xs hx => (races xs hx).1, fun xs hx => (races xs hx).2⟩
  · intro speed
    exact assemble h₀ hg hv (fun _ hb => affordablePath (h₀.trans hb))
      (fun b hb => millerWitness b (h₀.trans hb))
      (fun b hb => (speed b hb).2) (fun b hb => (speed b hb).1)

/-- Exact reformulation of the official statement for arbitrary certificate schemes.
The generator pays for failures. Only the verifier's speed has a length restriction. -/
theorem frozen_iff_minima :
    D3.Frozen ↔ ∃ (M : Machines) (b₀ : ℕ),
      65 ≤ b₀ ∧ GeneratorCorrect M ∧ VerifierCorrect M ∧ ∀ b ≥ b₀,
        (∀ p : ℕ, p.Prime → p.size = b → M.G p < (CM.U b : ℚ)) ∧
        (∀ n c, Nat.size n = b → List.length c ≤ budget b → M.v n c < CM.V b) := by
  constructor
  · rintro ⟨k, h, gen, ver, b₀, Z, out, g, ans, v, h₀, hg, hv, rest⟩
    let M : Machines := ⟨k, h, gen, ver, Z, out, g, ans, v⟩
    have ht : MeetsTarget M b₀ := ⟨h₀, hg, hv, rest⟩
    refine ⟨M, b₀, h₀, hg, hv, fun b hb => ?_⟩
    have speed := (target_iff_speed (M := M) h₀ hg hv).mp ht b hb
    exact ⟨(generatorBound_iff M b).mp speed.1, (verifierBound_iff M b).mp speed.2⟩
  · rintro ⟨M, b₀, h₀, hg, hv, speed⟩
    refine ⟨M.k, M.h, M.gen, M.ver, b₀, M.Z, M.out, M.g, M.ans, M.v, ?_⟩
    apply (target_iff_speed h₀ hg hv).mpr
    exact fun b hb => ⟨(generatorBound_iff M b).mpr (speed b hb).1,
      (verifierBound_iff M b).mpr (speed b hb).2⟩

/-- D supplies one fixed correct pair unconditionally. For this pair the entire
remaining target is exactly one strict inequality on all sufficiently large inputs. -/
theorem fixedPairABCD :
    ∃ (M : Machines) (u : ℕ → ℕ), GeneratorCorrect M ∧ VerifierCorrect M ∧
      (∀ n, ∀ z ∈ M.Z n, firstTime M.gen true n z = M.g n z) ∧
      (∀ n c, firstTime M.ver false n c = M.v n c) ∧
      (∀ p : ℕ, p.Prime → M.G p = ((u p + 1 : ℕ) : ℚ)) ∧
      ∀ b₀ ≥ 65, MeetsTarget M b₀ ↔
        ∀ b ≥ b₀, ∀ n : ℕ, n.size = b → u n + 2 < CM.V b := by
  obtain ⟨M, u, hg, hv, cost, speed⟩ := fixedPair
  obtain ⟨tg, tv⟩ := first_times hg hv
  refine ⟨M, u, hg, hv, tg, tv, cost, fun b₀ h₀ => ?_⟩
  rw [target_iff_speed h₀ hg hv]
  exact ⟨fun h b hb => (speed b (h₀.trans hb)).mp (h b hb),
    fun h b hb => (speed b (h₀.trans hb)).mpr (h b hb)⟩

/-- The single-bit route now takes only the winning CM comparison as input. -/
theorem frozen_of_winner (h : D3.HasWinner) : D3.Frozen :=
  D3.frozen_of_cm millerWitnessD3 h

/-- A fast primality decider suffices. Existence of such a decider remains open. -/
theorem frozen_of_fastDecider (h : D3.FastDecider) : D3.Frozen :=
  D3.frozen_of_decider millerWitnessD3 h

end BitRace.Integration

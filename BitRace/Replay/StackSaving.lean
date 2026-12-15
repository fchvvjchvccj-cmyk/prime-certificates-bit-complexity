import BitRace.Replay.StackFuel
import BitRace.Replay.Split

/-! Every correct generator can be sped up by any fixed additive amount
on all sufficiently large prime inputs. The threshold depends on the
compiled program. This is an existential transformation, not a bound on
the size of a practical table. -/
namespace BitRace.StackSaving

variable (P : EF.Candidate) {m : ℕ} (e : Label P.M.k ≃ Fin (m+1))

noncomputable def optimized : Machines :=
  { P.M with
    k := m
    gen := code e P.M.gen
    g := fun n z => firstTime (code e P.M.gen) true n z }

theorem optimized_correct (entry : e (pre 0) = 0) :
    GeneratorCorrect (optimized P e) := by
  intro n
  obtain ⟨mass, pf, clocks, yes, accepted⟩ := P.generator n
  refine ⟨mass, pf, fun z hz => ?_, yes, accepted⟩
  have r := (same_result e P.M.gen entry (clocks z hz).1).1
  exact ⟨(firstTime_spec r).2.2.1, (firstTime_spec r).2.2.2.1⟩

noncomputable def faster (entry : e (pre 0) = 0) : EF.Candidate :=
  ⟨optimized P e, optimized_correct P e entry, P.verifier⟩

theorem time_le (entry : e (pre 0) = 0) (n : ℕ) (z : Bits) (hz : z ∈ P.M.Z n) :
    (optimized P e).g n z ≤ P.M.g n z :=
  (firstTime_spec (same_result e P.M.gen entry ((P.generator n).2.2.1 z hz).1).1).2.1

theorem time_lt (entry : e (pre 0) = 0) {p : ℕ} (large : cutoff P.M.k ≤ p.size)
    (z : Bits) (hz : z ∈ P.M.ok p) : (optimized P e).g p z < P.M.g p z := by
  obtain ⟨mem, success⟩ := Finset.mem_filter.mp hz
  have old := ((P.generator p).2.2.1 z mem).1
  have ht := (firstTime_spec old).1.trans_le (firstTime_spec old).2.1
  have new := (same_result e P.M.gen entry old).2 success (no_flat P large)
  have le : (optimized P e).g p z ≤ P.M.g p z - 1 := (firstTime_spec new).2.1
  omega

/-- Every success saves a step. Failed leaves do not increase in cost,
so normalization by the success mass saves at least one step in expectation. -/
theorem expected_drop (entry : e (pre 0) = 0) {p : ℕ} (hp : p.Prime)
    (large : cutoff P.M.k ≤ p.size) : (optimized P e).G p + 1 ≤ P.M.G p := by
  have mass := EF.success_pos P hp
  change ((P.M.Z p).sum (fun z => weight z * ((optimized P e).g p z : ℚ))) /
    ((P.M.ok p).sum weight) + 1 ≤ _
  rw [Machines.G, div_add_one mass.ne', div_le_div_iff_of_pos_right mass, Machines.ok,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  split
  · rename_i ok
    have ht := time_lt P e entry large z (Finset.mem_filter.mpr ⟨hz, ok⟩)
    have ht' : ((optimized P e).g p z : ℚ) + 1 ≤ P.M.g p z := by exact_mod_cast ht
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left ht' (EF.weight_pos z).le
  · rw [add_zero]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (time_le P e entry p z hz))
      (EF.weight_pos z).le

/-- The actual verifier, answer function, clocks, random leaves and output
functions are preserved, including the answers on overlong certificates. -/
structure Preserved (D : EF.Candidate) : Prop where
  verifier : HEq P.M.ver D.M.ver
  answers : P.M.ans = D.M.ans
  clock : P.M.v = D.M.v
  leaves : P.M.Z = D.M.Z
  outputs : P.M.out = D.M.out
  speed : EF.VerifierJob P ↔ EF.VerifierJob D

theorem preserve (entry : e (pre 0) = 0) : Preserved P (faster P e entry) :=
  ⟨HEq.rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩

theorem save_bounded (c : ℕ) :
    ∃ D : EF.Candidate, Preserved P D ∧
      (∀ n, ∀ z ∈ P.M.Z n, D.M.g n z ≤ P.M.g n z) ∧
      D.M.k + 1 = 10^c * (P.M.k+1) ∧
      ∀ p : ℕ, p.Prime → max 3 (10^(c-1) * (P.M.k+1) + 1) ≤ p.size → D.M.G p + c ≤ P.M.G p := by
  induction c with
  | zero =>
    exact ⟨P, ⟨HEq.rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩, fun _ _ _ => le_rfl,
      by simp, fun _ _ _ => by simp⟩
  | succ c ih =>
    obtain ⟨B, keep, bound, count, cost⟩ := ih
    obtain ⟨e, h⟩ := labels B.M.k
    have eq := preserve B e h
    refine ⟨faster B e h,
      ⟨keep.verifier.trans eq.verifier, keep.answers.trans eq.answers,
        keep.clock.trans eq.clock, keep.leaves.trans eq.leaves,
        keep.outputs.trans eq.outputs, keep.speed.trans eq.speed⟩,
      fun n z hz => (time_le B e h n z (by rw [← keep.leaves]; exact hz)).trans (bound n z hz),
      ?_, fun p hp hs => ?_⟩
    · change 10 * B.M.k + 9 + 1 = _
      rw [pow_succ]
      linarith only [count]
    rw [Nat.add_sub_cancel] at hs
    have cmp := Nat.mul_le_mul_right (P.M.k+1)
      (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.sub_le c 1))
    have hi : cutoff B.M.k ≤ p.size := by unfold cutoff; omega
    have saving : (faster B e h).M.G p + 1 ≤ B.M.G p :=
      expected_drop B e h hp hi
    rw [Nat.cast_succ]
    linarith only [saving, cost p hp (by omega)]

theorem save_constant (c : ℕ) :
    ∃ D : EF.Candidate, Preserved P D ∧
      (∀ n, ∀ z ∈ P.M.Z n, D.M.g n z ≤ P.M.g n z) ∧
      ∃ b₀, ∀ p : ℕ, p.Prime → b₀ ≤ p.size → D.M.G p + c ≤ P.M.G p := by
  obtain ⟨D, keep, bound, _, win⟩ := save_bounded P c
  exact ⟨D, keep, bound, _, win⟩

/-- Any fixed additive overhead is harmless for the existential challenge.
No relaxation of the machine semantics or verifier time is needed. -/
def WeakF (M : Machines) (c : ℕ) : Prop :=
  Replay.EventuallyPrime fun p => M.G p ≤ (CM.U p.size : ℚ) + c

theorem strict_of_weak {c : ℕ} (hw : WeakF P.M c) :
    ∃ D : EF.Candidate, Preserved P D ∧ EF.GeneratorJob D := by
  obtain ⟨D, keep, _, m, save⟩ := save_constant P (c+1)
  obtain ⟨j, h⟩ := hw
  refine ⟨D, keep, max m j, fun b hb => (EF.generateAt_iff D b).mpr ?_⟩
  apply (Integration.generatorBound_iff D.M b).mpr
  intro p hp hs
  subst b
  have hs := save p hp (by omega)
  rw [Nat.cast_add, Nat.cast_one] at hs
  linarith only [hs, h p hp (by omega)]

theorem frozen_iff_weak_F :
    D3.Frozen ↔ ∃ (P : EF.Candidate) (c : ℕ), EF.VerifierJob P ∧ WeakF P.M c := by
  rw [EF.frozen_iff_jobs]
  constructor
  · rintro ⟨D, he, j, hf⟩
    refine ⟨D, 0, he, j, fun p hp hs => ?_⟩
    simpa using ((Integration.generatorBound_iff D.M p.size).mp
      ((EF.generateAt_iff D p.size).mp (hf _ hs)) p hp rfl).le
  · rintro ⟨B, c, he, hf⟩
    obtain ⟨D, keep, win⟩ := strict_of_weak B hf
    exact ⟨D, keep.speed.mp he, win⟩

end BitRace.StackSaving

import BitRace.Replay.TwoTests
import BitRace.Replay.Barriers

namespace BitRace.Replay

/-- On a successful leaf, certifying the bit word requires reading the
entire integer and both ends. Printing the word adds one step per bit. -/
theorem success_cost {S : Type} [Fintype S] (P : Plan S) (valid : Valid P.tree)
    {n : ℕ} {z : Bits} (hz : (P.tree n).accept z = true) :
    n.size + 2 * z.length + 2 ≤ (P.tree n).cost z := by
  obtain ⟨k, e, h0⟩ := addresses P.start
  have h := EF.accepted_read_cost (P.verifierCorrect e h0 valid) (n := n) (c := z) hz
  change n.size + z.length + 3 ≤ (P.tree n).time z + 1 at h
  unfold Tree.cost
  omega

/-- If F holds, every prime must have at least one sufficiently short witness.
It is insufficient to fit the verifier's much larger static length budget. -/
theorem short_certificate {S : Type} [Fintype S] (P : Plan S) (valid : Valid P.tree)
    {b p : ℕ} (hf : GenerateAll P.tree b) (hp : p.Prime) (hs : p.size = b) :
    ∃ z : Bits, (P.tree p).accept z = true ∧ b + 2 * z.length + 2 < CM.U b := by
  obtain ⟨k, e, h0⟩ := addresses P.start
  have fast := (P.generator_iff e h0 valid b).mpr hf
  obtain ⟨z, hz, cheap⟩ := short_success (P := P.candidate e h0 valid) fast hp hs
  have ha : (P.tree p).accept z = true := (Finset.mem_filter.mp hz).2
  have h := success_cost P valid ha
  rw [hs] at h
  exact ⟨z, ha, lt_of_le_of_lt h cheap⟩

/-- Generic half-mass reduction. On a prime the failure cap is charged
only on negative leaves, and the length cap only on positive leaves. -/
theorem frozen_of_half {S : Type} [Fintype S] (P : Plan S) (valid : Valid P.tree)
    {b₀ : ℕ} (he : ∀ b ≥ b₀, VerifyAll P.tree b)
    (h : ∀ b ≥ b₀, ∀ p : ℕ, p.Prime → p.size = b →
      (1 : ℚ) / 2 ≤ (P.tree p).mass ∧ ∃ L F : ℕ,
        (∀ z ∈ (P.tree p).good, z.length ≤ L) ∧
        (∀ z ∈ (P.tree p).bad, (P.tree p).cost z ≤ F) ∧ L + F ≤ CM.gap b + 1) :
    D3.Frozen := by
  apply frozen_of_replay P valid he (F := max b₀ 65)
  intro b hb p hp hs
  have h₀ : b₀ ≤ b := by omega
  obtain ⟨half, L, F, hL, hF, room⟩ := h b h₀ p hp hs
  exact Tree.pays_of_gap half (fun z hz => he b h₀ p hs z (Finset.mem_filter.mp hz).1)
    hL hF room (by omega)

namespace TwoTests.Tests

variable {S : Type} (D : Tests S)

/-- Only primes covered by exactly one branch require an extra cost check.
For a double success, E already implies F. -/
theorem remaining_iff {b p : ℕ} (hb : 65 ≤ b) (hp : p.Prime) (hs : p.size = b)
    (he : VerifyAll D.tree b) :
    (D.tree p).Pays b ↔
      (D.yes p false ≠ D.yes p true → D.u p false + D.u p true + 4 < CM.U b) := by
  have h₀ := (D.verify_iff b).mp he p hs false
  have h₁ := (D.verify_iff b).mp he p hs true
  have hv := CM.V_lt_U hb
  have hc := (D.cover p).mp hp
  rw [D.pays_iff, wins]
  cases hl : D.yes p false <;> cases hr : D.yes p true <;>
    simp [hl, hr] at hc ⊢
  omega

/-- A negative test on a prime may consume the exact gap, including both
wrapper instructions. No failed-test cap is needed on composite inputs. -/
theorem generates_of_cheap_miss {b : ℕ} (hb : 65 ≤ b) (he : VerifyAll D.tree b)
    (miss : ∀ p : ℕ, p.Prime → p.size = b →
      ∀ d, D.yes p d = false → D.u p d + 2 ≤ CM.gap b) :
    GenerateAll D.tree b := by
  intro p hp hs
  apply (D.remaining_iff hb hp hs he).mpr
  intro diff
  have h₀ := (D.verify_iff b).mp he p hs false
  have h₁ := (D.verify_iff b).mp he p hs true
  have hu := CM.U_eq_V_add_gap b
  cases hl : D.yes p false with
  | false => have := miss p hp hs false hl; omega
  | true =>
    have hr : D.yes p true = false := by
      rw [hl] at diff
      exact Bool.eq_false_iff.mpr (Ne.symm diff)
    have := miss p hp hs true hr
    omega

theorem frozen_of_cheap_miss [Fintype S] {b₀ : ℕ}
    (he : ∀ b ≥ b₀, ∀ n : ℕ, n.size = b → ∀ d, D.u n d + 2 < CM.V b)
    (miss : ∀ b ≥ b₀, ∀ p : ℕ, p.Prime → p.size = b →
      ∀ d, D.yes p d = false → D.u p d + 2 ≤ CM.gap b) : D3.Frozen := by
  have hv : ∀ b ≥ b₀, VerifyAll D.tree b := fun b hb => (D.verify_iff b).mpr (he b hb)
  exact frozen_of_replay D.plan D.valid (E := b₀) (F := max b₀ 65) hv
    (fun b hb => D.generates_of_cheap_miss (by omega) (hv b (by omega)) (miss b (by omega)))

end TwoTests.Tests

/-- Non-vacuity test with the existing polynomial decider and a three-step
rejecting alternative. This demonstrates the interface, not the missing E bound. -/
theorem example_plan :
    ∃ (S : Type) (_ : Fintype S) (P : Plan S), Valid P.tree ∧
      (∀ p : ℕ, p.Prime → (P.tree p).mass = 1 / 2) ∧
      (∀ b ≥ 65, VerifyAll P.tree b → GenerateAll P.tree b) := by
  obtain ⟨S, inst, M, q, _, _, _, _, t, z, _, _, spec⟩ := Machines.compressed_machines
  let D : TwoTests.Tests S := {
    K := fun d => if d then (fun _ => .stop false) else M
    q := fun _ => q
    yes := fun n d => if d then false else decide n.Prime
    steps := fun n d => if d then 1 else t n
    skips := fun n d => if d then 0 else z n
    trace := by
      intro n d
      cases d
      · exact (spec n).1
      · exact Machines.Trace.stop rfl
    cover := by intro n; simp
  }
  refine ⟨_, inferInstance, D.plan, D.valid, ?_, ?_⟩
  · intro p hp
    change (D.tree p).mass = _
    have h := D.mass_twice p
    have one : D.wins p = 1 := by simp [TwoTests.Tests.wins, D, hp]
    rw [one, Nat.cast_one] at h
    linarith
  · intro b hb he
    apply D.generates_of_cheap_miss hb he
    intro p hp hs d hd
    cases d
    · simp [D, hp] at hd
    · change 1 - 0 + 2 ≤ CM.gap b
      have := CM.gap_step (b := b) hb
      omega

end BitRace.Replay

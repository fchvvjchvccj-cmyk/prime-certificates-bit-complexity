import BitRace.Replay.FallbackTagged
import BitRace.Replay.FallbackCompare

/-! A nonempty class of genuine prime-recognizing schemes for which both
branches matter and the two budgets can be compared exactly. -/
namespace BitRace.Replay.Fallback.Tagged

open Machines
variable {S : Type}

def highBit (n : ℕ) := value none n.bits

/-- The marker is the second least significant bit, hence both the
3-mod-4 and 1-mod-4 odd prime classes are represented. -/
theorem highBit_odd (a : ℕ) : highBit (2 * a + 1) = a.bodd := by
  rw [highBit, Nat.bit1_bits]
  change a.bits.head?.getD false = _
  rw [Nat.bodd_eq_bits_head]
  cases a.bits <;> rfl

/-- Attach a tag to the terminal verdict. The program still reads and
computes the prime bit; its table is independent of the input. -/
theorem exists_scheme {P : S → UniformPair.Cmd S} {q : S} {duration : ℕ → ℕ}
    (decider : ∀ n : ℕ, Trace P (decide n.Prime) q n.bits [] [] (duration n) 0) :
    ∃ D : Scheme (Space S),
      D.MissBudget ∧
      ∀ n, D.A n + 1 = duration n ∧ D.L n = 0 ∧ D.R n = 0 ∧ D.W n = 0 ∧
        D.left n = (decide n.Prime && !highBit n) ∧
        D.right n = (decide n.Prime && highBit n) := by
  choose pivot spec using prime_tag decider
  let jump (n : ℕ) := route (S := S) (decide n.Prime) (highBit n)
  let D : Scheme (Space S) := {
    K := monitor P
    q := .inl (q, none)
    pivot := pivot
    jump := jump
    leftEnd := fun n => {pivot n with pc := jump n false}
    rightEnd := fun n => {pivot n with pc := jump n true}
    resumedEnd := fun n => {pivot n with pc := jump n true}
    A := fun n => duration n - 1
    L := fun _ => 0
    R := fun _ => 0
    W := fun _ => 0
    left := fun n => decide n.Prime && !highBit n
    right := fun n => decide n.Prime && highBit n
    prefixRun := fun n => (spec n).1
    branch := fun n => (spec n).2
    firstRun := fun _ => .nil _
    firstHalt := by intro n; simp [jump, route, monitor]
    secondRun := fun _ => .nil _
    secondHalt := by intro n; simp [jump, route, monitor]
    resume := fun _ _ => .nil _
    resumeHalt := by intro n _; simp [jump, route, monitor]
    cover := by intro n; cases highBit n <;> simp
  }
  refine ⟨D, ⟨0, fun p _ _ _ => ?_⟩, fun n => ?_⟩
  · change 0 + 0 ≤ 0 + CM.gap p.size + 1
    omega
  · have pos := (decider n).lt
    exact ⟨Nat.sub_add_cancel pos, rfl, rfl, rfl, rfl, rfl⟩

/-- Instantiate the scheme with the existing fixed polynomial decider.
For every prime the fair sampler needs 2(u+2) expected steps. The compiled
generator needs u+1, keeps the same verifier at u+2, and has success mass one.
No inequality u+2<V is asserted. -/
theorem unconditional_pair :
    ∃ (D : EF.Candidate) (R : EF.Candidate) (u : ℕ → ℕ),
      D.M.h = R.M.h ∧ HEq D.M.ver R.M.ver ∧ D.M.v = R.M.v ∧ D.M.ans = R.M.ans ∧
      (∀ p : ℕ, p.Prime →
        successMass D.M p = 1 ∧ failureWork D.M p = 0 ∧
        successMass R.M p = 1 / 2 ∧
        D.M.G p = ((u p + 1 : ℕ) : ℚ) ∧
        R.M.G p = ((2 * (u p + 2) : ℕ) : ℚ) ∧
        D.M.v p [highBit p] = u p + 2) ∧
      (∀ p : ℕ, p.Prime → (D.M.out p []).2 = [highBit p]) ∧
      (PrimeRejections D.M → EF.GeneratorJob D) := by
  obtain ⟨S, inst, M, q, _, _, _, _, t, z, _, _, spec⟩ := compressed_machines
  let u := fun n => t n - z n
  obtain ⟨T, hm, ht⟩ := exists_scheme (fun n => (spec n).1.compressed)
  obtain ⟨_, e, he⟩ := zero_entry T.q
  obtain ⟨_, v, hv⟩ := Replay.addresses T.q
  let D := T.candidate e v he hv
  let R := T.plan.candidate v hv T.valid
  refine ⟨D, R, u, rfl, HEq.rfl, rfl, rfl, ?_, ?_, fun pr => T.generator_of_E2 e v he hv pr hm⟩
  · intro p hp
    obtain ⟨a, l, r, w, left, right⟩ := ht p
    change T.A p + 1 = u p at a
    have rate : successMass (T.plan.machine v) p = 1 / 2 := by
      rw [T.sampler_rate, left, right]
      cases highBit p <;> norm_num [hp]
    obtain ⟨one, zero⟩ := T.probability_one e v hp
    refine ⟨one, zero, rate, ?_, ?_, ?_⟩
    · change (T.pair e v).G p = _
      rw [T.expected e v hp, Scheme.cost, l, w]
      split <;> rw [← a]
    · change ((T.plan.machine v).Z p).sum (fun z => weight z * ((T.plan.machine v).g p z : ℚ)) /
        successMass (T.plan.machine v) p = _
      rw [rate, T.sampler_numerator v, l, r, ← a]
      push_cast
      ring
    · change (T.tree p).time [highBit p] + 1 = _
      rw [T.time, l, r, ← a]
      simp
  · intro p hp
    change [!T.left p] = _
    rw [(ht p).2.2.2.2.1]
    simp [hp]

end BitRace.Replay.Fallback.Tagged

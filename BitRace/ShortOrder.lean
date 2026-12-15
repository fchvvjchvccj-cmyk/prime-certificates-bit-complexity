import BitRace.OrderRace
import BitRace.Replay.UniformShort
import BitRace.Replay.Composite.Integration

/-! A uniform all-prime handoff for the fixed word scanner. The reference
test uses (n-1).primeFactorsList. A correct backend must perform or replace
that work within the actual two-stack clock. There is no oracle here. -/
namespace BitRace.ShortOrder

open Replay WordScan

/-- Match the collaborator's executable specification. Its costs are
measured in the backend, not by the evaluator of this proposition. -/
def Implements {S : Type} (B : Backend S) (n : ℕ) :=
  ∀ z : Bits, z.length = width n.size →
    B.yes n z = EF.Criterion.LargeOrder.test n (OrderSample.base z)

theorem hits_of_implements {S : Type} {B : Backend S} {p : ℕ}
    (spec : Implements B p) : Hits B p := by
  intro z len good
  rw [spec z len]
  exact EF.Criterion.LargeOrder.test_iff.mpr good

/-- F needs only E2 and completeness on all sufficiently large primes.
E3 and the test's behavior on composites play no role in the payment proof. -/
theorem F_from_E2 {S : Type} (B : Backend S) {a m : ℕ} (hm : 2048 + 2*a ≤ m)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (hit : ∀ p : ℕ, p.Prime → m ≤ p.size → Hits B p) :
    ∀ b ≥ m, GenerateAll B.tree b := by
  apply B.rate_to_F (a := a) (by omega) e2
  exact fun p hp hs => .inr (rate B hp (by omega) (hit p hp hs))

/-- Plug-in point for the two teams. The backend, start address and timing
are shared. No factor-distribution or per-prime success premise is required. -/
theorem frozen {S : Type} [Fintype S] (B : Backend S) {a c m : ℕ}
    (hm : 2048 + 2*a ≤ m)
    (small : ∀ n : ℕ, n.size < m →
      (n.Prime → ∃ z : Bits, z.length = width n.size ∧ B.yes n z = true) ∧
      (∀ z : Bits, z.length = width n.size → B.yes n z = true → n.Prime))
    (spec : ∀ n : ℕ, m ≤ n.size → Implements B n)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c) : D3.Frozen := by
  refine B.frozen (a := a) (c := c) (m := m) (by omega) ?_
    (fun p hp hs => (small p hs).1 hp) e2 e3 ?_
  · intro n z len accept
    rcases lt_or_ge n.size m with tiny | large
    · exact (small n tiny).2 z len accept
    · rw [spec n large z len] at accept
      exact EF.Criterion.LargeOrder.sound (EF.Criterion.LargeOrder.test_iff.mp accept)
  · intro p hp hs
    exact .inr (rate B hp (by omega) (hits_of_implements (spec p hs)))

end BitRace.ShortOrder

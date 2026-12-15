module

public import BitRace.Model

@[expose] public section

namespace BitRace

/-- C. The square lower bound proved by `millerWitness` in `BitRace.MillerLower`. -/
def MillerWitness (b : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p.size = b ∧ b ^ 2 ≤ miller p

/-- B. One affordable path suffices for the Miller comparison. -/
def AffordablePath (b : ℕ) : Prop :=
  ∃ xs, path b xs ∧ bill b xs 1 ≤ b ^ 2

/-- F. The generator must beat every admissible path. -/
def GeneratorBound (M : Machines) (b : ℕ) : Prop :=
  ∀ xs, path b xs → ∀ r : ℕ, r.Prime → r.size = b → M.G r < (bill b xs 1 : ℚ)

/-- The witness may depend on the bit length but must work for every prime of that size. -/
theorem millerComparison {M : Machines} {b : ℕ} (hc : MillerWitness b)
    (hb : AffordablePath b) (hf : GeneratorBound M b) :
    ∃ p : ℕ, p.Prime ∧ p.size = b ∧
      ∀ r : ℕ, r.Prime → r.size = b → M.G r < (miller p : ℚ) := by
  obtain ⟨p, hp, hsize, hcost⟩ := hc
  obtain ⟨xs, hx, hbill⟩ := hb
  refine ⟨p, hp, hsize, fun r hr hbits => ?_⟩
  exact lt_of_lt_of_le (hf xs hx r hr hbits) (Nat.cast_le.mpr (hbill.trans hcost))

end BitRace

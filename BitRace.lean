module

public import BitRace.Correctness
public import BitRace.Miller

@[expose] public section

namespace BitRace

/-- E. Only the runtime bound, unlike correctness, has a length restriction. -/
def VerifierBound (M : Machines) (b : ℕ) : Prop :=
  ∀ xs, path b xs → ∀ (n : ℕ) (c : Bits),
    n.size = b → c.length ≤ budget b → M.v n c < bill b xs 0

/-- The final clauses for a specified machine pair and threshold. -/
def MeetsTarget (M : Machines) (b₀ : ℕ) : Prop :=
  65 ≤ b₀ ∧ GeneratorCorrect M ∧ VerifierCorrect M ∧
  ∀ b ≥ b₀,
    (∃ p : ℕ, p.Prime ∧ p.size = b ∧
      ∀ r : ℕ, r.Prime → r.size = b → M.G r < (miller p : ℚ)) ∧
    (∃ xs, path b xs) ∧
    ∀ xs, path b xs →
      (∀ p : ℕ, p.Prime → p.size = b → M.G p < (bill b xs 1 : ℚ)) ∧
      (∀ (n : ℕ) (c : Bits), n.size = b → c.length ≤ budget b → M.v n c < bill b xs 0)

/-- Conditional assembly. Constructing the machines and discharging the inputs are open. -/
theorem assemble {M : Machines} {b₀ : ℕ} (h₀ : 65 ≤ b₀)
    (hg : GeneratorCorrect M) (hv : VerifierCorrect M)
    (hb : ∀ b ≥ b₀, AffordablePath b) (hc : ∀ b ≥ b₀, MillerWitness b)
    (he : ∀ b ≥ b₀, VerifierBound M b) (hf : ∀ b ≥ b₀, GeneratorBound M b) :
    MeetsTarget M b₀ := by
  refine ⟨h₀, hg, hv, fun b h => ?_⟩
  obtain ⟨xs, hx, _⟩ := hb b h
  exact ⟨millerComparison (hc b h) (hb b h) (hf b h), ⟨xs, hx⟩,
    fun ys hy => ⟨hf b h ys hy, he b h ys hy⟩⟩

end BitRace

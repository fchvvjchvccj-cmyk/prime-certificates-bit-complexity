module

public import BitRace.Model

@[expose] public section

namespace BitRace

/-- D. Both generator clauses about runtime use the full random word. -/
def GeneratorCorrect (M : Machines) : Prop :=
  ∀ n, (M.Z n).sum weight = 1 ∧
    (∀ u ∈ M.Z n, ∀ w ∈ M.Z n, u <+: w → u = w) ∧
    (∀ z ∈ M.Z n,
      run M.k M.gen true n z (M.g n z) = some (M.out n z) ∧
      run M.k M.gen true n z (M.g n z - 1) = none) ∧
    (n.Prime → (M.ok n).Nonempty) ∧
    (∀ z ∈ M.ok n, let c := (M.out n z).2
      0 < c.length ∧ c.length ≤ budget n.size ∧ (M.ans n c).1 = true)

/-- D. Correctness is required even on oversized certificates. -/
def VerifierCorrect (M : Machines) : Prop :=
  ∀ n c, run M.h M.ver false n c (M.v n c) = some (M.ans n c) ∧
    run M.h M.ver false n c (M.v n c - 1) = none ∧
    ((M.ans n c).1 = true → n.Prime ∧ 0 < c.length ∧ c.length ≤ budget n.size)

/-- A successful generator leaf certifies primality via the same verifier. -/
theorem prime_of_success {M : Machines} (hg : GeneratorCorrect M) (hv : VerifierCorrect M)
    {n : ℕ} {z : Bits} (hz : z ∈ M.ok n) : n.Prime := by
  have accepted := ((hg n).2.2.2.2 z hz).2.2
  exact ((hv n (M.out n z).2).2.2 accepted).1

end BitRace

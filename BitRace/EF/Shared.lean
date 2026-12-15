import BitRace.ABCD

/-! Common contract for the two speed proofs. Each job may choose its own
threshold. Both use the same correct pair, including its programs and leaf sets. -/

namespace BitRace.EF

structure Candidate where
  M : Machines
  generator : GeneratorCorrect M
  verifier : VerifierCorrect M

/-- E can bound the fuel needed to return any result. D already identifies the answer. -/
def VerifyAt (M : Machines) (b : ℕ) : Prop :=
  ∀ (n : ℕ) (c : Bits), n.size = b → c.length ≤ budget b →
    ∃ t < CM.V b, ∃ r, run M.h M.ver false n c t = some r

/-- F may use a different upper bound for each leaf, including every failed attempt. -/
def GenerateAt (M : Machines) (b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p.size = b → ∃ T : Bits → ℕ,
    (∀ z ∈ M.Z p, ∃ r, run M.k M.gen true p z (T z) = some r) ∧
    (M.Z p).sum (fun z => weight z * (T z : ℚ)) <
      (CM.U b : ℚ) * (M.ok p).sum weight

def VerifierJob (P : Candidate) : Prop := ∃ e, ∀ b ≥ e, VerifyAt P.M b

def GeneratorJob (P : Candidate) : Prop := ∃ f, ∀ b ≥ f, GenerateAt P.M b

/-- A concrete correct pair exists. Speed for that pair is a separate question. -/
theorem candidate_exists : Nonempty Candidate := by
  obtain ⟨M, _, hg, hv, _⟩ := Integration.fixedPairABCD
  exact ⟨⟨M, hg, hv⟩⟩

end BitRace.EF

import BitRace.ABCD

/-! Alternative division of work for one-bit certificates. The common input
is a single finite controller. Neither job has to guess the other's clock. -/
namespace BitRace.EF

open BitRace.Machines

variable {S : Type}

/-- First job: one finite program and entry decide primality on every input. -/
def DecidesPrime (P : S → UniformPair.Cmd S) (q : S) : Prop :=
  ∀ n : ℕ, ∃ t z, Trace P (decide n.Prime) q n.bits [] [] t z

/-- Second job: bound all terminating traces of that same program after removing
skips. The output flag is arbitrary, so the time proof need not establish correctness. -/
def TraceBudget (P : S → UniformPair.Cmd S) (q : S) : Prop :=
  ∃ e, ∀ b ≥ e, ∀ (n : ℕ), n.size = b → ∀ (flag : Bool) (t z : ℕ),
    Trace P flag q n.bits [] [] t z → t - z + 2 < CM.V b

theorem frozen_of_trace_jobs [Fintype S] {P : S → UniformPair.Cmd S} {q : S}
    (correct : DecidesPrime P q) (speed : TraceBudget P q) : D3.Frozen := by
  choose t z h using correct
  obtain ⟨e, he⟩ := speed
  apply Integration.frozen_of_winner
  exact D3.cm_of_compressed_trace h ⟨e, fun b hb n hs =>
    he b hb n hs _ _ _ (h n)⟩

/-- A sufficient arithmetic test. The exact test above is less restrictive. -/
theorem traceBudget_of_square {P : S → UniformPair.Cmd S} {q : S} {e : ℕ}
    (h : ∀ b ≥ e, ∀ (n : ℕ), n.size = b → ∀ (flag : Bool) (t z : ℕ),
      Trace P flag q n.bits [] [] t z → 3 * (t - z + 2) ≤ 2 * b ^ 2) :
    TraceBudget P q := by
  refine ⟨max e 2048, fun b hb n hs flag t z ht => ?_⟩
  have h₁ := h b ((le_max_left _ _).trans hb) n hs flag t z ht
  have h₂ := CM.two_sq_lt_three_V ((le_max_right _ _).trans hb)
  omega

end BitRace.EF

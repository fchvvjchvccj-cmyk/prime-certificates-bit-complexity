import BitRace.Replay.FallbackBounds

namespace BitRace.Replay.Fallback.Scheme

variable {S : Type} {k h : ℕ} (D : Scheme S) (e : Label S ≃ Fin (k+1))
  (v : Addr S ≃ Fin (h+1))

theorem sampler_numerator (p : ℕ) :
    ((D.plan.machine v).Z p).sum (fun z => weight z *
      ((D.plan.machine v).g p z : ℚ)) =
        ((2 * D.A p + D.L p + D.R p + 6 : ℕ) : ℚ) / 2 := by
  change (D.tree p).leaves.sum (fun z => weight z * ((D.tree p).cost z : ℚ)) = _
  rw [D.leaves]
  simp [Tree.cost, weight, tree, Tree.time]
  ring

theorem sampler_rate (p : ℕ) :
    successMass (D.plan.machine v) p =
      (((D.left p).toNat + (D.right p).toNat : ℕ) : ℚ) / 2 := by
  change ((D.tree p).leaves.filter (fun z => (D.tree p).accept z = true)).sum weight = _
  rw [D.leaves, Finset.sum_filter]
  simp [weight]
  cases D.left p <;> cases D.right p <;> norm_num

/-- When only the second test accepts, the fair sampler repays both the
shared prefix and the missed test. W−R measures exactly how resumption
changes the cost, with no natural-number truncation in this identity. -/
theorem right_only {p : ℕ} (h₀ : D.left p = false) (h₁ : D.right p = true) :
    (D.plan.machine v).G p + D.W p =
      (D.pair e v).G p + D.A p + D.R p + 4 := by
  have hp := (D.cover p).mpr (.inr h₁)
  rw [D.expected e v hp]
  change _ / successMass (D.plan.machine v) p + _ = _
  rw [D.sampler_numerator v, D.sampler_rate v, cost, h₀, h₁]
  norm_num
  ring

/-- If the first test is the only success, the whole right attempt
disappears, including its own copy of the prefix. -/
theorem left_only {p : ℕ} (h₀ : D.left p = true) (h₁ : D.right p = false) :
    (D.plan.machine v).G p =
      (D.pair e v).G p + D.A p + D.R p + 4 := by
  have hp := (D.cover p).mpr (.inl h₀)
  rw [D.expected e v hp]
  change _ / successMass (D.plan.machine v) p = _
  rw [D.sampler_numerator v, D.sampler_rate v, cost, h₀, h₁]
  norm_num
  ring

/-- No general pointwise speedup is claimed on double successes.
E2 still implies the required bound in this case. -/
theorem both {p : ℕ} (h₀ : D.left p = true) (h₁ : D.right p = true) :
    (D.pair e v).G p ≤ (D.plan.machine v).G p ↔ D.L p ≤ D.R p + 2 := by
  have hp := (D.cover p).mpr (.inl h₀)
  rw [D.expected e v hp]
  change _ ≤ _ / successMass (D.plan.machine v) p ↔ _
  rw [D.sampler_numerator v, D.sampler_rate v, cost, h₀, h₁]
  have eq : D.L p ≤ D.R p + 2 ↔ (D.L p : ℚ) ≤ D.R p + 2 := by norm_cast
  rw [eq]
  norm_num
  constructor <;> intro H <;> linarith

/-- E is unchanged and reduces to two tests for every input. -/
theorem verification_iff (entry : e (enter none D.q) = 0) (start : v (active D.q) = 0) :
    EF.VerifierJob (D.candidate e v entry start) ↔
      ∃ m, ∀ n : ℕ, m ≤ n.size →
        D.A n + max (D.L n) (D.R n) + 3 < CM.V n.size := by
  let C := D.candidate e v entry start
  constructor
  · rintro ⟨m, he⟩
    refine ⟨m, fun n hn => ?_⟩
    have h := (Integration.verifierBound_iff C.M n.size).mp
      ((EF.verifyAt_iff C n.size).mp (he _ hn))
    have h' := (D.two_probes v n _).mp (fun c hc => h n c rfl hc)
    have h0 : D.A n + D.L n + 3 < CM.V n.size := h' false
    have h1 : D.A n + D.R n + 3 < CM.V n.size := h' true
    omega
  · rintro ⟨m, he⟩
    refine ⟨m, fun b hb => (EF.verifyAt_iff C b).mpr ?_⟩
    apply (Integration.verifierBound_iff C.M b).mpr
    intro n c hs hc
    subst b
    have h := he n hb
    apply (D.two_probes v n (CM.V n.size)).mpr _ c hc
    intro d
    split <;> omega

theorem frozen_of_max [Fintype S] {m : ℕ}
    (speed : ∀ n : ℕ, m ≤ n.size →
        D.A n + max (D.L n) (D.R n) + 3 < CM.V n.size)
    (miss : D.MissBudget) : D3.Frozen := by
  obtain ⟨_, g, hg⟩ := zero_entry D.q
  obtain ⟨_, w, hw⟩ := addresses D.q
  have he := (D.verification_iff g w hg hw).mpr ⟨m, speed⟩
  have h := (verifier_iff_E23 D.plan w hw D.valid).mp
    ((D.verifier_unchanged g w hg hw).mp he)
  exact D.frozen_of_E23 w hw h.1 h.2 miss

end BitRace.Replay.Fallback.Scheme

import BitRace.Replay.VerifierFuel
import BitRace.Replay.StackSaving

/-! Eliminate fixed additive slack in the verifier bound. We cannot assume
the verifier reads both ends on rejecting inputs. Instead a long stack-free
run would extend to a budgeted certificate violating the old time bound. -/
namespace BitRace.StackSaving

variable (P : EF.Candidate) {m : ℕ} (e : Label P.M.h ≃ Fin (m+1))

noncomputable def fasterVerifier : Machines :=
  { P.M with
    h := m
    ver := code e P.M.ver
    v := fun n c => firstTime (code e P.M.ver) false n c }

theorem verifier_correct (entry : e (pre 0) = 0) :
    VerifierCorrect (fasterVerifier P e) := by
  intro n c
  obtain ⟨ok, _, sound⟩ := P.verifier n c
  have ht := (same_verdict e P.M.ver entry ok).1
  exact ⟨(firstTime_spec ht).2.2.1, (firstTime_spec ht).2.2.2.1, sound⟩

noncomputable def vCandidate (entry : e (pre 0) = 0) : EF.Candidate :=
  ⟨fasterVerifier P e, P.generator, verifier_correct P e entry⟩

theorem verifier_le (entry : e (pre 0) = 0) (n : ℕ) (c : Bits) :
    (fasterVerifier P e).v n c ≤ P.M.v n c :=
  (firstTime_spec (same_verdict e P.M.ver entry (P.verifier n c).1).1).2.1

/-- One-step improvement of any common worst-case bound in the indicated range.
The proof may choose a different hostile certificate on the *same* integer. -/
theorem improve_limit (entry : e (pre 0) = 0) {n limit : ℕ}
    (long : 2 * (P.M.h+1) * (n.size+1) < limit)
    (fits : limit ≤ budget n.size)
    (bound : ∀ c : Bits, c.length ≤ budget n.size → P.M.v n c ≤ limit)
    (c : Bits) (hc : c.length ≤ budget n.size) : (fasterVerifier P e).v n c < limit := by
  have ok := run_mono (P.verifier n c).1 (bound c hc)
  rcases (same_verdict e P.M.ver entry ok).2 with fast | live
  · have le : (fasterVerifier P e).v n c ≤ limit - 1 := (firstTime_spec fast).2.1
    omega
  · have ext := live.extend (by rw [Nat.size_eq_bits_len]; omega)
    rw [Nat.sub_add_cancel (by omega)] at ext
    obtain ⟨w, len, _, no⟩ := ext.witness []
    have yes := run_mono (P.verifier n w).1 (bound w (len.trans fits))
    rw [run_eq_loop, no] at yes
    contradiction

private theorem big_enough {b C : ℕ} (h : max 2048 (max (6 * (P.M.h+1)) C) ≤ b) :
    2 * (P.M.h+1) * (b+1) < CM.V b + C ∧ CM.V b + C ≤ budget b := by
  have hi : 6 * (P.M.h+1) ≤ b := by omega
  have ll := CM.two_sq_lt_three_V (b := b) (by omega)
  have uu := (CM.V_le_U b).trans (CM.U_le_square (by omega))
  constructor
  · have le := Nat.mul_le_mul_right (b+1) hi
    have pos : 1 ≤ b := by omega
    nlinarith
  · have := (show C ≤ b by omega)
    unfold budget
    nlinarith

def Allow (M : Machines) (C : ℕ) : Prop :=
  ∃ j, ∀ n : ℕ, j ≤ n.size → ∀ c : Bits, c.length ≤ budget n.size →
    M.v n c < CM.V n.size + C

def WeakE (M : Machines) (C : ℕ) : Prop :=
  ∃ j, ∀ n : ℕ, j ≤ n.size → ∀ c : Bits, c.length ≤ budget n.size →
    M.v n c ≤ CM.V n.size + C

theorem allow_step (entry : e (pre 0) = 0) {C : ℕ} (h : Allow P.M (C+1)) :
    Allow (vCandidate P e entry).M C := by
  obtain ⟨j, h⟩ := h
  refine ⟨max j (max 2048 (max (6 * (P.M.h+1)) C)), fun n hn => ?_⟩
  obtain ⟨le, fits⟩ := big_enough P (b := n.size) (C := C) (by omega)
  apply improve_limit P e entry le fits
  intro c hc
  have := h n (by omega) c hc
  omega

theorem allow_zero : Allow P.M 0 ↔ EF.VerifierJob P := by
  constructor
  · rintro ⟨j, h⟩
    refine ⟨j, fun b hb => (EF.verifyAt_iff P b).mpr ?_⟩
    apply (Integration.verifierBound_iff P.M b).mpr
    intro n c hs hc
    subst b
    exact h n hb c hc
  · rintro ⟨j, h⟩
    exact ⟨j, fun n hn c hc => (Integration.verifierBound_iff P.M n.size).mp
      ((EF.verifyAt_iff P _).mp (h _ hn)) n c rfl hc⟩

/-- The verifier transformation leaves every generator cost and all
answers unchanged, including answers on oversized strings. -/
theorem allow_strict {C : ℕ} (h : Allow P.M C) :
    ∃ D : EF.Candidate, D.M.G = P.M.G ∧ D.M.ans = P.M.ans ∧
      (∀ n c, D.M.v n c ≤ P.M.v n c) ∧ EF.VerifierJob D := by
  induction C generalizing P with
  | zero => exact ⟨P, rfl, rfl, fun _ _ => le_rfl, (allow_zero P).mp h⟩
  | succ C ih =>
    obtain ⟨e, he⟩ := labels P.M.h
    obtain ⟨D, hg, ha, ht, ok⟩ := ih _ (allow_step P e he h)
    exact ⟨D, hg, ha, fun n c => (ht n c).trans (verifier_le P e he n c), ok⟩

theorem strict_of_weak_E {C : ℕ} (h : WeakE P.M C) :
    ∃ D : EF.Candidate, D.M.G = P.M.G ∧ D.M.ans = P.M.ans ∧
      (∀ n c, D.M.v n c ≤ P.M.v n c) ∧ EF.VerifierJob D := by
  obtain ⟨j, h⟩ := h
  refine allow_strict P (C := C + 1) ⟨j, fun n hn c hc => ?_⟩
  have := h n hn c hc
  omega

/-- Neither clock needs to beat the CM bill strictly in the precursor
construction. The two additive errors may be different fixed constants. -/
theorem frozen_iff_fixed_slack :
    D3.Frozen ↔ ∃ (D : EF.Candidate) (a b : ℕ), WeakE D.M a ∧ WeakF D.M b := by
  constructor
  · intro h
    obtain ⟨D, c, he, hf⟩ := frozen_iff_weak_F.mp h
    obtain ⟨j, hj⟩ := (allow_zero D).mpr he
    exact ⟨D, 0, c, ⟨j, fun n hn w hw => (hj n hn w hw).le⟩, hf⟩
  · rintro ⟨B, a, b, he, hf⟩
    obtain ⟨D, eq, _, _, win⟩ := strict_of_weak_E B he
    apply frozen_iff_weak_F.mpr
    refine ⟨D, b, win, ?_⟩
    unfold WeakF
    rw [eq]
    exact hf

end BitRace.StackSaving

import BitRace.Speed

/-! Screening criteria. Operation counts become time lower bounds only when
the concrete implementation really pays the stated per-operation cost. -/

namespace BitRace.Replay

/-- A fast randomized generator must have at least one *successful* leaf
strictly below U for each prime. No lower bound on its probability is assumed. -/
theorem short_success {P : EF.Candidate} {b p : ℕ} (hf : EF.GenerateAt P.M b)
    (hp : p.Prime) (hs : p.size = b) :
    ∃ z ∈ P.M.ok p, P.M.g p z < CM.U b := by
  have h := (Integration.generatorBound_iff P.M b).mp ((EF.generateAt_iff P b).mp hf) p hp hs
  unfold Machines.G at h
  apply (div_lt_iff₀ (EF.success_pos P hp)).mp at h
  by_contra! bad
  apply h.not_ge
  rw [Finset.mul_sum]
  calc
    _ ≤ (P.M.ok p).sum (fun z => weight z * (P.M.g p z : ℚ)) := by
      apply Finset.sum_le_sum
      intro z hz
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bad z hz)) (EF.weight_pos z).le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (by intro z _ _; exact mul_nonneg (EF.weight_pos z).le (Nat.cast_nonneg _))

/-- The exact addition-chain interface used by the Lucas shared-power result. -/
def Chain (v : List ℕ) : Prop :=
  v.head? = some 1 ∧ ∀ (i u : ℕ), 0 < i → v[i]? = some u →
    ∃ x ∈ v.take i, ∃ y ∈ v.take i, u = x + y

theorem Chain.exponent_le {v : List ℕ} (hv : Chain v) (i u : ℕ) (hi : v[i]? = some u) :
    u ≤ 2 ^ i := by
  induction i using Nat.strong_induction_on generalizing u with
  | ind i ih =>
    by_cases h : i = 0
    · subst i
      have he := hv.1
      rw [List.head?_eq_getElem?] at he
      rw [he] at hi
      simp_all
    obtain ⟨x, hx, y, hy, rfl⟩ := hv.2 i u (by omega) hi
    have bound (a : ℕ) (ha : a ∈ v.take i) : a ≤ 2 ^ (i - 1) := by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ha
      have hj' := (List.getElem?_eq_some_iff.mp hj).choose
      rw [List.length_take] at hj'
      have lt : j < i := by omega
      rw [List.getElem?_take_of_lt lt] at hj
      exact (ih j lt a hj).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have step : 2 ^ i = 2 ^ (i - 1) * (2 : ℕ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have := bound x hx
    have := bound y hy
    omega

/-- At least b−1 additions are required even if intermediate powers can be shared. -/
theorem chain_length {b p : ℕ} {v : List ℕ} (hb : 65 ≤ b) (hp : p.Prime)
    (hs : p.size = b) (hv : Chain v) (hm : p-1 ∈ v) : b - 1 ≤ v.length - 1 := by
  have low : 2 ^ (b - 1) ≤ p := Nat.lt_size.mp (by omega)
  have odd := hp.eq_two_or_odd
  have ne : 2 ^ (b - 1) ≠ p := by
    rw [show b - 1 = b - 2 + 1 by omega, pow_succ]
    have ht := Nat.lt_two_pow_self (n := b - 2)
    omega
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have len := (List.getElem?_eq_some_iff.mp hi).choose
  have hu := hv.exponent_le _ _ hi
  by_contra! h
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show i < b - 1 by omega)
  omega

/-- A full-width write after every addition is incompatible with F if it
occurs on every success for even one prime at the length being tested. -/
theorem no_full_width_generator {P : EF.Candidate} {b p : ℕ} (hb : 65 ≤ b)
    (hp : p.Prime) (hs : p.size = b)
    (writes : ∀ z ∈ P.M.ok p, ∃ v : List ℕ, Chain v ∧ p-1 ∈ v ∧
      b * (v.length - 1) ≤ P.M.g p z) : ¬ EF.GenerateAt P.M b := by
  intro hf
  obtain ⟨z, hz, cheap⟩ := short_success (P := P) hf hp hs
  obtain ⟨v, hv, hm, pay⟩ := writes z hz
  exact (cheap.trans (CM.U_lt_mul_pred hb)).not_ge
    ((Nat.mul_le_mul_left b (chain_length hb hp hs hv hm)).trans pay)

/-- E fails as soon as one budgeted input actually incurs b(b−1) steps. -/
theorem no_slow_verification {P : EF.Candidate} {b n : ℕ} {c : Bits} (hb : 65 ≤ b)
    (hs : n.size = b) (hc : c.length ≤ budget b)
    (pay : b * (b - 1) ≤ P.M.v n c) : ¬ EF.VerifyAt P.M b := by
  intro he
  have cheap := (Integration.verifierBound_iff P.M b).mp ((EF.verifyAt_iff P b).mp he) n c hs hc
  exact ((cheap.trans (CM.V_lt_U hb)).trans (CM.U_lt_mul_pred hb)).not_ge pay

/-- The old trial range alone is already above budget if actually scanned. -/
theorem full_scan_over_budget {b : ℕ} (hb : 65 ≤ b) :
    CM.U b < UniformPair.limit b - 1 := by
  have e : UniformPair.limit b = 128 * b * (b+1)^5 + 6 := by
    unfold UniformPair.limit UniformPair.spanBound UniformPair.side
    ring
  rw [e]
  have h := Nat.pow_le_pow_right (show 0 < b + 1 by omega) (show 1 ≤ 5 by decide)
  rw [pow_one] at h
  have h' := Nat.mul_le_mul_left (128 * b) h
  have : CM.U b ≤ 128 * b * (b + 1) ^ 5 := (CM.U_le_square hb).trans
    (le_trans (by nlinarith) h')
  omega

end BitRace.Replay

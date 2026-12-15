import BitRace.Replay.Gap

/-! An explicit divisor bound for counting the possible orders of short
bases. Small-prime constants are certified by finite kernel computations.
Only the proof uses the prime factorization of an integer. -/
namespace BitRace.ShortOrder
open Finset

private def fee (p : ℕ) : ℕ :=
  if p < 3 then 18 else if p < 5 then 13 else if p < 7 then 10 else
  if p < 11 then 8 else if p < 17 then 6 else if p < 23 then 5 else
  if p < 37 then 4 else if p < 67 then 3 else if p < 131 then 2 else
  if p < 256 then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem total_fee :
    ∑ p ∈ (range 256).filter Nat.Prime, fee p = 153 := by decide +kernel

private theorem fee_bound (n : ℕ) : ∑ p ∈ n.primeFactors, fee p ≤ 153 := by
  rw [← total_fee]
  have eq : ∑ p ∈ n.primeFactors, fee p =
      ∑ p ∈ n.primeFactors.filter (· < 256), fee p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp h
    have : 256 ≤ p := le_of_not_gt fun lt => h (mem_filter.mpr ⟨hp,lt⟩)
    unfold fee
    split_ifs <;> omega
  rw [eq]
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
  intro p hp
  obtain ⟨mem,lt⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr lt, Nat.prime_of_mem_primeFactors mem⟩

private theorem small_exp {p e : ℕ} (hp : 2 ≤ p) (he : e ≤ 11) :
    (e+1)^8 ≤ 2^(fee p) * p^e := by
  have test (r c : ℕ) (lower : r ≤ p)
      (checked : ∀ i : Fin 12, (i.val+1)^8 ≤ 2^c * r^i.val) :
      (e+1)^8 ≤ 2^c * p^e :=
    (checked ⟨e,by omega⟩).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower e))
  unfold fee
  split_ifs
  · exact test 2 18 hp (by decide +kernel)
  · exact test 3 13 (by omega) (by decide +kernel)
  · exact test 5 10 (by omega) (by decide +kernel)
  · exact test 7 8 (by omega) (by decide +kernel)
  · exact test 11 6 (by omega) (by decide +kernel)
  · exact test 17 5 (by omega) (by decide +kernel)
  · exact test 23 4 (by omega) (by decide +kernel)
  · exact test 37 3 (by omega) (by decide +kernel)
  · exact test 67 2 (by omega) (by decide +kernel)
  · exact test 131 1 (by omega) (by decide +kernel)
  · exact test 256 0 (by omega) (by decide +kernel)

private theorem exp_bound {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e+1)^8 ≤ 2^(fee p) * p^e := by
  induction e with
  | zero => exact small_exp hp (by decide)
  | succ e ih =>
    by_cases sm : e + 1 ≤ 11
    · exact small_exp hp sm
    have inc : (e+2)^8 ≤ 2*(e+1)^8 := by
      have h := Nat.pow_le_pow_left (show 12*(e+2) ≤ 13*(e+1) by omega) 8
      rw [mul_pow, mul_pow] at h
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 12^8)
      exact h.trans (by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide))
    calc
      _ ≤ 2*(e+1)^8 := inc
      _ ≤ p * (2^(fee p) * p^e) := Nat.mul_le_mul hp ih
      _ = _ := by rw [pow_succ p e]; ring

/-- Uniform, explicit and independent of asymptotic divisor estimates. -/
theorem tau_eighth (n : ℕ) : n.divisors.card ^ 8 ≤ 2^153 * n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2^fee p * p^(n.factorization p) := by
      apply Finset.prod_le_prod
      exact fun p hp => exp_bound (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = 2^(∑ p ∈ n.primeFactors, fee p) * n := by
      rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (fee_bound n))

end BitRace.ShortOrder

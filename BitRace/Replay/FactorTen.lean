import BitRace.Replay.Gap

/-! 用十次幂的精确局部分配，缩短带标记短字所需的起始位数。
    只用于计数，不在机器上计算任何完整因子分解。 -/
namespace BitRace.ShortOrder
open Finset

private def fee (p : ℕ) : ℕ :=
  if p < 3 then 26 else if p < 5 then 20 else if p < 7 then 15 else
  if p < 11 then 12 else if p < 13 then 10 else if p < 17 then 9 else
  if p < 23 then 8 else if p < 31 then 7 else if p < 43 then 6 else
  if p < 67 then 5 else if p < 131 then 4 else if p < 257 then 3 else
  if p < 521 then 2 else if p < 1024 then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7200000 in
private theorem total_fee :
    ∑ p ∈ (range 1024).filter Nat.Prime, fee p = 447 := by decide +kernel

private theorem fee_bound (n : ℕ) : ∑ p ∈ n.primeFactors, fee p ≤ 447 := by
  rw [← total_fee]
  have eq : ∑ p ∈ n.primeFactors, fee p =
      ∑ p ∈ n.primeFactors.filter (· < 1024), fee p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp h
    have : 1024 ≤ p := le_of_not_gt fun lt => h (mem_filter.mpr ⟨hp,lt⟩)
    unfold fee
    rw [ite_eq_right (by omega : ¬ p < 3)]
    rw [ite_eq_right (by omega : ¬ p < 5)]
    rw [ite_eq_right (by omega : ¬ p < 7)]
    rw [ite_eq_right (by omega : ¬ p < 11)]
    rw [ite_eq_right (by omega : ¬ p < 13)]
    rw [ite_eq_right (by omega : ¬ p < 17)]
    rw [ite_eq_right (by omega : ¬ p < 23)]
    rw [ite_eq_right (by omega : ¬ p < 31)]
    rw [ite_eq_right (by omega : ¬ p < 43)]
    rw [ite_eq_right (by omega : ¬ p < 67)]
    rw [ite_eq_right (by omega : ¬ p < 131)]
    rw [ite_eq_right (by omega : ¬ p < 257)]
    rw [ite_eq_right (by omega : ¬ p < 521)]
    rw [ite_eq_right (by omega : ¬ p < 1024)]
  rw [eq]
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
  intro p hp
  obtain ⟨mem,lt⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr lt, Nat.prime_of_mem_primeFactors mem⟩

set_option maxHeartbeats 800000 in
private theorem small_exp {p e : ℕ} (hp : 2 ≤ p) (he : e ≤ 14) :
    (e+1)^10 ≤ 2^(fee p) * p^e := by
  have test (r c : ℕ) (lower : r ≤ p)
      (checked : ∀ i : Fin 15, (i.val+1)^10 ≤ 2^c * r^i.val) :
      (e+1)^10 ≤ 2^c * p^e :=
    (checked ⟨e,by omega⟩).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower e))
  unfold fee
  by_cases h3 : p < 3
  · rw [ite_eq_left h3]
    exact test 2 26 hp (by decide +kernel)
  rw [ite_eq_right h3]
  by_cases h5 : p < 5
  · rw [ite_eq_left h5]
    exact test 3 20 (by omega) (by decide +kernel)
  rw [ite_eq_right h5]
  by_cases h7 : p < 7
  · rw [ite_eq_left h7]
    exact test 5 15 (by omega) (by decide +kernel)
  rw [ite_eq_right h7]
  by_cases h11 : p < 11
  · rw [ite_eq_left h11]
    exact test 7 12 (by omega) (by decide +kernel)
  rw [ite_eq_right h11]
  by_cases h13 : p < 13
  · rw [ite_eq_left h13]
    exact test 11 10 (by omega) (by decide +kernel)
  rw [ite_eq_right h13]
  by_cases h17 : p < 17
  · rw [ite_eq_left h17]
    exact test 13 9 (by omega) (by decide +kernel)
  rw [ite_eq_right h17]
  by_cases h23 : p < 23
  · rw [ite_eq_left h23]
    exact test 17 8 (by omega) (by decide +kernel)
  rw [ite_eq_right h23]
  by_cases h31 : p < 31
  · rw [ite_eq_left h31]
    exact test 23 7 (by omega) (by decide +kernel)
  rw [ite_eq_right h31]
  by_cases h43 : p < 43
  · rw [ite_eq_left h43]
    exact test 31 6 (by omega) (by decide +kernel)
  rw [ite_eq_right h43]
  by_cases h67 : p < 67
  · rw [ite_eq_left h67]
    exact test 43 5 (by omega) (by decide +kernel)
  rw [ite_eq_right h67]
  by_cases h131 : p < 131
  · rw [ite_eq_left h131]
    exact test 67 4 (by omega) (by decide +kernel)
  rw [ite_eq_right h131]
  by_cases h257 : p < 257
  · rw [ite_eq_left h257]
    exact test 131 3 (by omega) (by decide +kernel)
  rw [ite_eq_right h257]
  by_cases h521 : p < 521
  · rw [ite_eq_left h521]
    exact test 257 2 (by omega) (by decide +kernel)
  rw [ite_eq_right h521]
  by_cases h1024 : p < 1024
  · rw [ite_eq_left h1024]
    exact test 521 1 (by omega) (by decide +kernel)
  rw [ite_eq_right h1024]
  exact test 1024 0 (by omega) (by decide +kernel)

private theorem exp_bound {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e+1)^10 ≤ 2^(fee p) * p^e := by
  induction e with
  | zero => exact small_exp hp (by decide)
  | succ e ih =>
    by_cases sm : e + 1 ≤ 14
    · exact small_exp hp sm
    have inc : (e+2)^10 ≤ 2*(e+1)^10 := by
      have h := Nat.pow_le_pow_left (show 15*(e+2) ≤ 16*(e+1) by omega) 10
      rw [mul_pow, mul_pow] at h
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 15^10)
      exact h.trans (by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide))
    calc
      _ ≤ 2*(e+1)^10 := inc
      _ ≤ p * (2^(fee p) * p^e) := Nat.mul_le_mul hp ih
      _ = _ := by rw [pow_succ p e]; ring

set_option exponentiation.threshold 512 in
/-- 任意自然数的约数个数统一界。 -/
theorem tau_tenth (n : ℕ) : n.divisors.card ^ 10 ≤ 2^447 * n := by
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

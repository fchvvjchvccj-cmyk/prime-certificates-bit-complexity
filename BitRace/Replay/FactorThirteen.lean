import BitRace.Replay.OrderCount

/-! Explicit thirteenth-power divisor bound. Each odd prime receives a
dyadic allowance, as does 2. Nothing here is evaluated by the machine. -/
namespace BitRace.ShortOrder
open Finset

private def charge (m c p : ℕ) := if p < 2*m then c else 0

private theorem charge_sum (n m c : ℕ) :
    ∑ p ∈ n.primeFactors, charge m c p ≤ m*c := by
  have card : (n.primeFactors.filter (· < 2*m)).card ≤ m := by
    apply le_trans _ (card_range m).le
    apply card_le_card_of_injOn (fun p => (p-1)/2)
    · intro p hp
      obtain ⟨_,hs⟩ := mem_filter.mp hp
      apply mem_range.mpr
      change (p-1)/2 < m
      omega
    · intro p hp q hq he
      have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      have pq := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
      have := pp.eq_two_or_odd
      have odd := pq.eq_two_or_odd
      have lp := pp.two_le
      have lq := pq.two_le
      change (p-1)/2 = (q-1)/2 at he
      omega
  simpa only [charge, ← sum_filter, sum_const, smul_eq_mul] using Nat.mul_le_mul_right c card

private def fee13 (p : ℕ) :=
  charge 2 12 p +
  charge 4 7 p +
  charge 8 4 p +
  charge 16 4 p +
  charge 32 2 p +
  charge 64 2 p +
  charge 128 2 p +
  charge 256 1 p +
  charge 512 1 p +
  charge 1024 1 p +
  charge 2048 1 p +
  charge 4096 1 p

private theorem total_13 (n : ℕ) : ∑ p ∈ n.primeFactors, fee13 p ≤ 8532 := by
  simp only [fee13, sum_add_distrib]
  have h2 := charge_sum n 2 12
  have h4 := charge_sum n 4 7
  have h8 := charge_sum n 8 4
  have h16 := charge_sum n 16 4
  have h32 := charge_sum n 32 2
  have h64 := charge_sum n 64 2
  have h128 := charge_sum n 128 2
  have h256 := charge_sum n 256 1
  have h512 := charge_sum n 512 1
  have h1024 := charge_sum n 1024 1
  have h2048 := charge_sum n 2048 1
  have h4096 := charge_sum n 4096 1
  omega

set_option maxHeartbeats 1600000 in
private theorem small_13 {p e : ℕ} (hp : 2 ≤ p) (he : e ≤ 18) :
    (e+1)^13 ≤ 2^(fee13 p) * p^e := by
  have test (r c : ℕ) (lower : r ≤ p)
      (checked : ∀ i : Fin 19, (i.val+1)^13 ≤ 2^c * r^i.val)
      (le : c ≤ fee13 p) : (e+1)^13 ≤ 2^fee13 p * p^e :=
    (checked ⟨e,by omega⟩).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le) (Nat.pow_le_pow_left lower e))
  by_cases h2 : p < 4
  · exact test 2 38 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_left]
      decide)
  by_cases h4 : p < 8
  · exact test 4 26 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_left, ite_eq_right]
      decide)
  by_cases h8 : p < 16
  · exact test 8 19 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_left, ite_eq_right]
      decide)
  by_cases h16 : p < 32
  · exact test 16 15 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_left, ite_eq_right]
      decide)
  by_cases h32 : p < 64
  · exact test 32 11 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_left, ite_eq_right]
      decide)
  by_cases h64 : p < 128
  · exact test 64 9 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_left, ite_eq_right]
      decide)
  by_cases h128 : p < 256
  · exact test 128 7 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_left, ite_eq_right]
      decide)
  by_cases h256 : p < 512
  · exact test 256 5 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_left, ite_eq_right]
      decide)
  by_cases h512 : p < 1024
  · exact test 512 4 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_left, ite_eq_right]
      decide)
  by_cases h1024 : p < 2048
  · exact test 1024 3 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_left, ite_eq_right]
      decide)
  by_cases h2048 : p < 4096
  · exact test 2048 2 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_left, ite_eq_right]
      decide)
  by_cases h4096 : p < 8192
  · exact test 4096 1 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_left, ite_eq_right]
      decide)
  exact test 8192 0 (by omega) (by decide +kernel) (by
      simp (disch := omega) only [fee13, charge, ite_eq_right]
      decide)

private theorem exp_13 {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e+1)^13 ≤ 2^(fee13 p) * p^e := by
  induction e with
  | zero => exact small_13 hp (by decide)
  | succ e ih =>
    by_cases sm : e + 1 ≤ 18
    · exact small_13 hp sm
    have inc : (e+2)^13 ≤ 2*(e+1)^13 := by
      have h := Nat.pow_le_pow_left (show 19*(e+2) ≤ 20*(e+1) by omega) 13
      rw [mul_pow, mul_pow] at h
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 19^13)
      exact h.trans (by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide))
    calc
      _ ≤ 2*(e+1)^13 := inc
      _ ≤ p * (2^(fee13 p) * p^e) := Nat.mul_le_mul hp ih
      _ = _ := by rw [pow_succ p e]; ring

set_option exponentiation.threshold 9000 in
theorem tau_thirteen (n : ℕ) : n.divisors.card ^ 13 ≤ 2^8532 * n := by
  by_cases hn : n = 0
  · rw [hn, Nat.mul_zero, Nat.divisors_zero, card_empty, zero_pow (by decide : 13 ≠ 0)]
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2^fee13 p * p^(n.factorization p) := by
      apply Finset.prod_le_prod
      exact fun p hp => exp_13 (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = 2^(∑ p ∈ n.primeFactors, fee13 p) * n := by
      rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (total_13 n))

theorem maxDiv_13 {p : ℕ} (hp : p.Prime) : maxDiv p ^ 13 ≤ 2^(8532+p.size) := by
  obtain ⟨m, mem, eq⟩ := exists_mem_eq_sup (range p) (nonempty_range_iff.mpr hp.ne_zero)
    (fun m => m.divisors.card)
  rw [maxDiv, eq, pow_add]
  exact (tau_thirteen m).trans
    (Nat.mul_le_mul_left _ ((mem_range.mp mem).le.trans (Nat.lt_size_self p).le))

end BitRace.ShortOrder

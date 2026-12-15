import Mathlib

/-! 完全整数化的约数函数界。小素数的常数只取决于固定参数，
    实际控制器既不求约数个数，也不枚举这些额外素数。 -/

namespace BitRace.EF.Criterion.DivisorBound

open Finset

variable {D n q : ℕ}

theorem factor (hD : 0 < D) (hq : 2 ≤ q) (e : ℕ) :
    (e+1)^D ≤ (if q < 2^D then D^D else 1) * q^e := by
  split
  · have h₁ : e+1 ≤ D*(e/D+1) := by
      have := Nat.mod_lt e hD
      have := Nat.mod_add_div e D
      rw [mul_add,mul_one]
      omega
    have h₂ := h₁.trans (Nat.mul_le_mul_left _ (show e/D+1 ≤ 2^(e/D) from Nat.lt_two_pow_self))
    apply (Nat.pow_le_pow_left h₂ D).trans
    rw [mul_pow,← pow_mul]
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_le_pow_left hq _)
  next h =>
    apply (Nat.pow_le_pow_left (show e+1 ≤ 2^e from Nat.lt_two_pow_self) D).trans
    rw [one_mul,← pow_mul,mul_comm e,pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt h) _

theorem tau_pow (hD : 0 < D) (hn : 0 < n) :
    n.divisors.card^D ≤ (D^D)^(2^D) * n := by
  rw [Nat.card_divisors hn.ne', ← Finset.prod_pow]
  apply (prod_le_prod (s := n.primeFactors)
    (f := fun q => (n.factorization q+1)^D)
    (g := fun q => (if q < 2^D then D^D else 1)*q^(n.factorization q))
    (fun q hq => factor hD (Nat.prime_of_mem_primeFactors hq).two_le _)).trans
  rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne',
    ← prod_filter,prod_const]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by positivity)
  have hc : {q ∈ n.primeFactors | q < 2^D} ⊆ range (2^D) :=
    fun q hq => mem_range.mpr (mem_filter.mp hq).2
  simpa only [card_range] using card_le_card hc

/-- 参数 D=2^r，以二进制位数给出直接上界。 -/
theorem tau_bits {b r : ℕ} (hn : 0 < n) (hb : n < 2^b) (hd : D = 2^r) :
    n.divisors.card ≤ 2^(r * 2^D + (b+(D-1))/D) := by
  have hp : 0 < D := by rw [hd]; positivity
  apply (Nat.pow_le_pow_iff_left hp.ne').mp
  apply (tau_pow hp hn).trans
  have ht : D^D = 2^(r*D) := by rw [pow_mul,← hd]
  rw [ht,← pow_mul,← pow_mul]
  have hceil : b ≤ ((b+(D-1))/D)*D := by
    have h := Nat.mod_add_div (b+(D-1)) D
    have := Nat.mod_lt (b+(D-1)) hp
    rw [mul_comm _ D]
    omega
  calc
    _ ≤ 2^(r*D*2^D) * 2^b := Nat.mul_le_mul_left _ hb.le
    _ = 2^(r*D*2^D+b) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [add_mul]; nlinarith only [hceil])

end BitRace.EF.Criterion.DivisorBound

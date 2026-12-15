import BitRace.EF.Criterion.DivisorBound

/-! 显式大数常数。把小于 256 的素数按区间分组计费，
    不依赖解析数论或外部计算表。 -/

namespace BitRace.EF.Criterion.DivisorBound

open Finset

def tax (q : ℕ) : ℕ :=
  if q < 16 then 24 else if q < 32 then 8 else if q < 64 then 3 else if q < 256 then 2 else 0

theorem max_tax : (∑ q ∈ (range 256).filter Nat.Prime, tax q) = 277 := by
  decide +kernel

theorem double_exp (e : ℕ) : (e+1)^8 ≤ 2^8*16^e := by
  have h₁ : e+1 ≤ 2*(e/2+1) := by omega
  have h₂ := h₁.trans (Nat.mul_le_mul_left 2
    (show e/2+1 ≤ 2^(e/2) from Nat.lt_two_pow_self))
  apply (Nat.pow_le_pow_left h₂ 8).trans
  rw [mul_pow,← pow_mul,show e/2*8=4*(e/2*2) by omega,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < 16 by decide) (by omega))

theorem large {q : ℕ} (h : 32 ≤ q) (e : ℕ) :
    (e+1+1)^8 ≤ 256*q^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hx : (2*(e+1+1+1))^8 ≤ (3*(e+1+1))^8 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow,mul_pow] at hx
    have hy : 3^8 ≤ 2^8*q := by omega
    rw [pow_succ q]
    nlinarith only [hx,Nat.mul_le_mul hy ih]

theorem tax_factor {q : ℕ} (hq : 2 ≤ q) (e : ℕ) : (e+1)^8 ≤ 2^tax q*q^e := by
  unfold tax
  split
  next h =>
    have ht := factor (by decide : 0 < 8) hq e
    rw [ite_eq_left (show q < 2^8 by omega)] at ht
    exact ht
  next h =>
    split
    · exact (double_exp _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    next h' =>
      split
      · cases e with
        | zero => norm_num
        | succ e =>
          rw [pow_succ' q]
          apply (large (by omega : 32 ≤ q) e).trans
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
      next h'' =>
        split
        · cases e with
          | zero => norm_num
          | succ e =>
            rw [pow_succ' q]
            apply (large (by omega : 32 ≤ q) e).trans
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega)
        next h₀ =>
          have ht := factor (by decide : 0 < 8) hq e
          rw [ite_eq_right (show ¬ q < 2^8 by omega)] at ht
          exact ht

theorem tax_bound (n : ℕ) : (∑ q ∈ n.primeFactors, tax q) ≤ 277 := by
  have he : (∑ q ∈ n.primeFactors, tax q) =
      ∑ q ∈ n.primeFactors.filter (· < 256), tax q := by
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hn
    have h := (not_and.mp (mt mem_filter.mpr hn)) hq
    simp only [tax, ite_eq_right (by omega : ¬ q < 16), ite_eq_right (by omega : ¬ q < 32),
      ite_eq_right (by omega : ¬ q < 64), ite_eq_right h]
  rw [he,← max_tax]
  apply sum_le_sum_of_subset
  intro q hq
  obtain ⟨hx,hy⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_range.mpr hy, Nat.prime_of_mem_primeFactors hx⟩

set_option exponentiation.threshold 512 in
theorem uniform {n b : ℕ} (hn : 0 < n) (hb : n < 2^b) :
    n.divisors.card ≤ 2^((277+b+7)/8) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
  rw [Nat.card_divisors hn.ne',← Finset.prod_pow,← pow_mul]
  apply (prod_le_prod (s := n.primeFactors)
    (f := fun q => (n.factorization q+1)^8)
    (g := fun q => 2^tax q * q^(n.factorization q))
    (fun q hq => tax_factor (Nat.prime_of_mem_primeFactors hq).two_le _)).trans
  rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne',prod_pow_eq_pow_sum]
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (tax_bound n)) hb.le
  rw [← pow_add] at ht
  exact ht.trans (Nat.pow_le_pow_right (by decide) (by omega))

end BitRace.EF.Criterion.DivisorBound

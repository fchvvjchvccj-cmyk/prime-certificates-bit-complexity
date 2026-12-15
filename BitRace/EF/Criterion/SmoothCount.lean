import Mathlib

/-! 用小素数构成互素的分子、分母。以下界只用于可靠性证明，机器不构造这些分数。 -/

namespace BitRace.EF.Criterion.Smooth

open Finset Nat

def pool (H : ℕ) := (range (H+1)).filter Nat.Prime

theorem mem_pool {p H : ℕ} : p ∈ pool H ↔ p.Prime ∧ p ≤ H := by
  rw [pool,mem_filter,mem_range,Nat.lt_succ_iff,and_comm]

variable {H b N k J : ℕ}

/-- 中心二项式的每个素因子幂至多等于最上层的整数。 -/
theorem population (h : 8 ≤ H) : H ≤ H.size*((pool H).card+1) := by
  let m := H/2
  let S := pool (2*m)
  let f := fun p => p ^ m.centralBinom.factorization p
  have hm : 4 ≤ m := by unfold m; omega
  have hi : 2*m ≤ H := by unfold m; omega
  have hP : ∏ p ∈ S, f p = m.centralBinom := by
    refine Eq.trans ?_ (Nat.prod_pow_factorization_centralBinom m)
    refine prod_filter_of_ne fun p _ hp => ?_
    exact of_not_not fun hn => hp (by simp [f,factorization_eq_zero_of_not_prime _ hn])
  have hS : S ⊆ pool H := fun _ hp => mem_pool.mpr
    ⟨(mem_pool.mp hp).1,(mem_pool.mp hp).2.trans hi⟩
  have he : m.centralBinom ≤ (2^H.size)^(pool H).card := by
    rw [← hP]
    apply le_trans _ (Nat.pow_le_pow_right (by positivity : 0 < 2^H.size) (card_le_card hS))
    rw [← prod_const]
    exact prod_le_prod fun _ _ =>
      (Nat.pow_factorization_choose_le (by omega : 0 < 2*m)).trans (hi.trans (Nat.lt_size_self H).le)
  have hl := (Nat.four_pow_lt_mul_centralBinom _ hm).trans_le
    (Nat.mul_le_mul (show m ≤ 2^H.size from (by omega : m ≤ H).trans (Nat.lt_size_self H).le) he)
  rw [show 4 = (2:ℕ)^2 by decide,← pow_mul,← pow_mul,← pow_add,
    Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hl
  rw [mul_add,mul_one]
  unfold m at hl
  omega

theorem paired_factorial (k : ℕ) : 2^k * k.factorial ≤ (k+1)^k := by
  have hf : ∏ i ∈ range k, (i+1) = k.factorial := by
    induction k with
    | zero => simp
    | succ k ih => rw [prod_range_succ,ih,Nat.factorial_succ,mul_comm]
  have hg : ∏ i ∈ range k, (k-i) = k.factorial := by
    rw [← hf,← prod_range_reflect (fun i => i+1) k]
    exact prod_congr rfl fun i hi => by have := mem_range.mp hi; omega
  have ht : ∏ i ∈ range k, (4*((i+1)*(k-i))) ≤ ∏ _ ∈ range k, (k+1)^2 := by
    apply prod_le_prod
    intro i hi
    have hh : i+1 + (k-i) = k+1 := by have := mem_range.mp hi; omega
    nlinarith [sq_nonneg ((i:ℤ)+1-(k-i:ℕ))]
  rw [prod_mul_distrib,prod_mul_distrib,hf,hg,prod_const,prod_const,card_range,
    show 4 = (2:ℕ)^2 by decide,pow_right_comm,pow_right_comm (k+1),← sq,← mul_pow] at ht
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ht

theorem many_subsets (h : (k+1)*J ≤ 2*(N+1-k)) : J^k ≤ N.choose k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 2^k by positivity) (Nat.factorial_pos k))
  calc
    _ ≤ (k+1)^k*J^k := Nat.mul_le_mul_right _ (paired_factorial _)
    _ ≤ 2^k*(N+1-k)^k := by rw [← mul_pow,← mul_pow]; exact Nat.pow_le_pow_left h _
    _ ≤ 2^k*N.descFactorial k := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc]

end BitRace.EF.Criterion.Smooth

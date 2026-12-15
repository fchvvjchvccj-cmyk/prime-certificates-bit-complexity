import BitRace.Replay.QuotientDescend

/-! Newton identities in coefficient order. No division occurs
in the identity, so it can be reduced modulo an arbitrary input. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
open scoped Classical
variable {K ι : Type} [Field K]

noncomputable def front (S : Finset ι) (x : ι → K) :=
  ∏ i ∈ S, (1-C (x i)*X)

theorem backwards (S : Finset ι) (x : ι → K) :
    (∏ i ∈ S, (X-C (x i))).reverse = front S x := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [front,prod_empty,prod_empty,reverse,natDegree_one,reflect_one,pow_zero]
  | @insert i s fresh ih =>
    rw [prod_insert fresh,reverse_mul_of_domain,ih]
    have e : (X-C (x i)).reverse = 1-C (x i)*X := by
      rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one]
    rw [e,front,front,prod_insert fresh]

theorem partial_sum {Q R : K[X]} {x : K} (link : Q=(1-C x*X)*R) (j : ℕ) :
    R.coeff j = ∑ i ∈ range (j+1), Q.coeff (j-i)*x^i := by
  induction j with
  | zero =>
    rw [zero_add,sum_range_one,link,sub_mul,one_mul,mul_assoc,Nat.sub_zero,coeff_sub,
      coeff_C_mul,coeff_X_mul_zero,mul_zero,sub_zero,pow_zero,mul_one]
  | succ j ih =>
    have e : Q.coeff (j+1) = R.coeff (j+1)-x*R.coeff j := by
      rw [link,sub_mul,one_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul]
    rw [sum_range_succ',Nat.sub_zero,pow_zero,mul_one,e,ih]
    simp only [Nat.succ_sub_succ_eq_sub,pow_succ,← mul_assoc,← Finset.sum_mul]
    ring

theorem logarithmic (S : Finset ι) (x : ι → K) :
    (front S x).derivative = ∑ i ∈ S, C (-x i) * front (S.erase i) x := by
  rw [front,derivative_prod_finset]
  apply sum_congr rfl
  intro i _
  rw [derivative_sub,derivative_one,derivative_C_mul_X,zero_sub,map_neg,mul_comm]
  rfl

theorem newton (S : Finset ι) (x : ι → K) (j : ℕ) :
    (front S x).coeff (j+1)*((j:K)+1) =
      -∑ i ∈ range (j+1), (front S x).coeff (j-i) * (∑ u ∈ S, x u ^ (i+1)) := by
  rw [← coeff_derivative,logarithmic,finsetSum_coeff]
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := range (j+1)),← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have e : front S x = (1-C (x i)*X)*front (S.erase i) x := by
    unfold front
    exact (mul_prod_erase S _ hi).symm
  rw [coeff_C_mul,partial_sum e,Finset.mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  ring

end BitRace.PowerClass.Scalar

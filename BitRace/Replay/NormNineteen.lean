import BitRace.Replay.NormOrbit

/-! 模十九的两份九次因子。以一个范数表示同时生成，首项不含除法。 -/

namespace BitRace.NormOrbit.Nineteen
open Polynomial
variable {A : Type} [CommRing A]

noncomputable def u : A[X] := 2*X^9+X^8-4*X^7+3*X^6+5*X^5-5*X^4-3*X^3+4*X^2-X-2
noncomputable def v : A[X] := -X^8+X^6-X^5-X^4+X^3-X

noncomputable def factor (x y : A) : A[X] := C y * u + C x * v

set_option maxHeartbeats 1000000 in
theorem norm_identity :
    (u : A[X])^2 + 19*v^2 = 4*cyclotomic 19 A := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [cyclotomic_prime]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,u,v]
  ring

theorem product (x y : A) :
    factor x y * factor (-x) y =
      C ((2*y)^2)*cyclotomic 19 A - C (x^2+19*y^2)*v^2 := by
  simp only [factor,map_neg,map_pow,map_mul,map_add,map_ofNat]
  linear_combination (C y)^2 * (norm_identity (A:=A))

theorem split {x y : A} (norm : x^2+19*y^2=0) :
    factor x y * factor (-x) y = C ((2*y)^2)*cyclotomic 19 A := by
  rw [product,norm,map_zero,zero_mul,sub_zero]

theorem top {x y : A} (unit : IsUnit (2*y)) [Nontrivial A] :
    (factor x y).natDegree = 9 ∧ (factor x y).leadingCoeff=2*y := by
  have a : (factor x y).natDegree ≤ 9 := by
    unfold factor u v
    compute_degree!
  have b : (factor x y).coeff 9 = 2*y := by
    simp only [factor,u,v,coeff_add,coeff_C_mul,coeff_sub,coeff_neg,
      coeff_X_pow,coeff_X,coeff_ofNat_mul]
    norm_num
    ring
  have eq := natDegree_eq_of_le_of_coeff_ne_zero a (b ▸ unit.ne_zero)
  exact ⟨eq,by rw [leadingCoeff,eq,b]⟩

theorem width {x y n : ℕ} (eq : n=x^2+19*y^2) :
    x+5*y < 2^((n.size+1)/2+1) := by
  have b : n < (2^((n.size+1)/2))^2 := by
    rw [← pow_mul]
    exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have a : (x+5*y)^2 ≤ 4*n := by
    rw [eq]
    nlinarith [sq_nonneg ((x:ℤ)-5*y)]
  rw [pow_succ]
  by_contra! g
  nlinarith [Nat.pow_le_pow_left g 2]

end BitRace.NormOrbit.Nineteen

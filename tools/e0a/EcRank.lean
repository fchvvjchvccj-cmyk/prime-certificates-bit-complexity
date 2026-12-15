import EcSeed
namespace BitRace.Ec
open Matrix

theorem rankBound {F : Type*} [Field F] {n w : ℕ} (x y : Fin n → F)
    (hx : Function.Injective x) (hy : ∀ i, y i ≠ 0)
    (A : Matrix (Fin n) (Fin w) F) (B : Matrix (Fin w) (Fin n) F)
    (e : ∀ i j, (A*B) i j=y i * x i ^ j.val) : n≤w := by
  have h : A*B=diagonal y * vandermonde x := by
    ext i j
    rw [diagonal_mul, vandermonde_apply,e]
  have hu : IsUnit (A*B) := by
    rw [h, isUnit_iff_isUnit_det, det_mul,det_diagonal]
    apply IsUnit.mul
    · exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hy i)
    · exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx)
  have u := (rank_mul_le_left A B).trans (rank_le_card_width A)
  rw [rank_of_isUnit _ hu, Fintype.card_fin, Fintype.card_fin] at u
  exact u

theorem digits {F : Type*} [Field F] {s : ℕ} (x : F) (a b : Fin s → F)
    (w e : Fin s → ℕ) (D : ℕ)
    (bound : ∀ i, e i ≤ D) (read : ∀ i, a i=b i*x^(w i)) :
    (∏ i, a i ^ e i * b i ^ (D-e i)) = (∏ i, b i ^ D)*x^(∑ i, w i * e i) := by
  rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [read, mul_pow,pow_mul]
  calc
    _ = (b i ^ e i * b i ^ (D-e i)) * (x ^ w i) ^ e i := by ring
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le (bound i)]

theorem spectral (x y : ℝ) :
    (x^2+y^2)/2 ≤ x^2+x*y+y^2 ∧ x^2+x*y+y^2 ≤ 3*(x^2+y^2)/2 :=
  ⟨by nlinarith [sq_nonneg (x+y)], by nlinarith [sq_nonneg (x-y)]⟩

end BitRace.Ec

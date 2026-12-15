import tools.e3.JointRow
namespace BitRace.JointGrid
noncomputable section
open Polynomial Matrix Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
def top (z : ℤ) : Polynomial ℤ := X^5 + C z
def mix (z t : ℤ) : Polynomial ℤ := X^6 + C z*X^5+C z*X-C (z*t)
def block (z t : ℤ) (i h : ℕ) :=
  top z^(i-min i h)*X^(h-min i h)*mix z t^min i h

theorem mainTerm (z t : ℤ) (i h : ℕ) :
    (block z t i h).Monic ∧ (block z t i h).natDegree=5*i+h := by
  have u : (top z).Monic := by unfold top;apply monic_X_pow_add_C;decide
  have du : (top z).natDegree=5 := by unfold top;compute_degree!
  have v : (mix z t).Monic := by unfold mix;apply monic_of_natDegree_le_of_coeff_eq_one 6 <;> compute_degree!
  have dv : (mix z t).natDegree=6 := by unfold mix;compute_degree!
  unfold block
  constructor
  · exact ((u.pow _).mul (monic_X_pow _)).mul (v.pow _)
  rw [natDegree_mul ((u.pow _).mul (monic_X_pow _)).ne_zero (v.pow _).ne_zero,
    natDegree_mul (u.pow _).ne_zero (monic_X_pow _).ne_zero,natDegree_pow,
    natDegree_pow,natDegree_pow,natDegree_X,du,dv]
  omega

def mat (c z t U V : ℤ) : Matrix (Fin 125) (Fin 125) ℤ :=
  Matrix.of fun i j => c^(8-i.val/5-min (i.val/5) (i.val%5)) *
    (block z t (i.val/5) (i.val%5)).coeff j.val * U^(j.val/5)*V^(j.val%5)

theorem triangle (c z t U V : ℤ) : (mat c z t U V).det = c^130*U^1500*V^250 := by
  have lower : (mat c z t U V).IsLowerTriangular := by
    intro i j lt
    change i<j at lt
    have w := (mainTerm z t (i.val/5) (i.val%5)).2
    simp [mat,coeff_eq_zero_of_natDegree_lt (show (block z t (i.val/5) (i.val%5)).natDegree<j.val by omega)]
  rw [Matrix.det_of_isLowerTriangular _ lower]
  have m (i : Fin 125) : mat c z t U V i i =
      c^(8-i.val/5-min (i.val/5) (i.val%5))*U^(i.val/5)*V^(i.val%5) := by
    obtain ⟨mon,d⟩ := mainTerm z t (i.val/5) (i.val%5)
    have a := mon.coeff_natDegree
    rw [show (block z t (i.val/5) (i.val%5)).natDegree=i.val by omega] at a
    simp [mat,a]
  simp_rw [m]
  rw [prod_mul_distrib,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]
  congr 3
end
end BitRace.JointGrid

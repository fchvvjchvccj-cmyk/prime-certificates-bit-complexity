import Mathlib
namespace BitRace.JointGrid
set_option maxHeartbeats 1800000
variable {P C k t l z e : ℤ}

def lin (z x : ℤ) := x+z
def bi (z t x y : ℤ) := x*y+z*x+z*y-z*t
def row (C z t x y : ℤ) (a i h : ℕ) :=
  C^(a-i-min i h)*lin z x^(i-min i h)*y^(h-min i h)*bi z t x y^min i h

theorem centers (ec : e ∣ C) (ek : e=1+P*k) (inv : C^8 ∣ P*z-1)
    (sq : e^2 ∣ t-k-(1+P*k)*l) : e ∣ lin z k ∧ e^2 ∣ bi z t k l := by
  have v : e^2 ∣ P*z-1 :=
    (pow_dvd_pow_of_dvd ec 2).trans ((pow_dvd_pow C (by decide : 2≤8)).trans inv)
  have u := (dvd_pow_self e (by decide : 2≠0)).trans v
  constructor
  · have d : lin z k=z*e-(P*z-1)*k := by rw [ek];unfold lin;ring
    rw [d];exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left u _)
  · have d : bi z t k l= -z*(t-k-(1+P*k)*l)-(P*z-1)*(k*l) := by unfold bi;ring
    rw [d];exact dvd_sub (dvd_mul_of_dvd_right sq _) (dvd_mul_of_dvd_left v _)

theorem belongs (ec : e ∣ C) (u : e ∣ lin z k) (v : e^2 ∣ bi z t k l)
    (a i h : ℕ) : e^a ∣ row C z t k l a i h := by
  have w := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd ec (a-i-min i h))
    (pow_dvd_pow_of_dvd u (i-min i h))) (pow_dvd_pow_of_dvd v (min i h))
  rw [← pow_add,← pow_mul,← pow_add] at w
  unfold row
  rw [mul_right_comm _ (l^_) (bi _ _ _ _ ^ _)]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow e (by omega)).trans w) _

theorem capture {I : Type} [Fintype I] (f c w : I → ℤ) (D : ℤ)
    (d : ∀ i, D ∣ f i) (bound : ∀ i, |f i|≤w i)
    (height : ∑ i, |c i| * w i < D) : ∑ i, c i*f i=0 := by
  have dv : D ∣ ∑ i, c i*f i := Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (d i) _
  have u : |∑ i, c i*f i|<D := by
    apply lt_of_le_of_lt _ height
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul];gcongr;exact bound i
  by_contra bad
  have h := Int.le_of_dvd (abs_pos.mpr bad) (show D ∣ |∑ i, c i*f i| by
    rcases le_total 0 (∑ i, c i*f i) with m|m
    · rwa [abs_of_nonneg m]
    rwa [abs_of_nonpos m,dvd_neg])
  omega
end BitRace.JointGrid

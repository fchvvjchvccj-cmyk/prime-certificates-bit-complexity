import EcRank
namespace BitRace.Ec

theorem binary (u v : ℕ) (h : v≤1) :
    (2:ℤ)^u*3^v+2^u=2*2^(u+v) := by
  rw [pow_add]
  interval_cases v <;> ring

theorem degLoss {g j a X D h : ℝ} (p : 4≤D) (q : 0<g)
    (round : (g*h-D*j)^2 ≤ g^2/4)
    (s : a≥g/4-3) (r : X ≤ j-a-9) (t : j≤g/2)
    (d : g^2≤D*(g+(g/2-j)^2)) :
    D*X*(D-1)+g*h*(h+1)+2*D^2 < 2*D*h*j := by
  have dp : 0<D := by linarith
  have b : g*h ≤ D*j+g/2 := by
    by_contra! e
    nlinarith [mul_pos (sub_pos.mpr e) (show 0<g*h-D*j+g/2 by linarith)]
  have l : D*j ≤ D*g/2 := by nlinarith
  have w : 0 ≤ D*g := by positivity
  have u : D*g*(D-1)*X ≤ D*g*(D-1)*(j-g/4-6) := by
    apply mul_le_mul_of_nonneg_left (by linarith)
    exact mul_nonneg w (by linarith)
  apply (mul_lt_mul_iff_left₀ q).mp
  nlinarith [mul_le_mul_of_nonneg_left d (show 0≤D by linarith),
    mul_le_mul_of_nonneg_left b q.le, mul_le_mul_of_nonneg_left l q.le,
    mul_le_mul_of_nonneg_left p (sq_nonneg g),mul_le_mul_of_nonneg_left p q.le,
    mul_le_mul_of_nonneg_left p w]

end BitRace.Ec

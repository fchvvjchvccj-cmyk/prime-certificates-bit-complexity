import MidScale
/-! 归一化仿射表达式和带整除的图坐标。 -/
namespace BitRace.Mid
variable {K : Type*} [Field K]

theorem chart (j r l x s : K) (hs : s≠0) (hj : j≠0) (hx : x≠0) :
    let c := x^2*j
    let a := x^2*r/s
    let b := x^4*l/s^2
    let v := x^4/s/c
    (b+a*v-v^2)/c^2=Ray.modulus j r l/(s^2*j^4) ∧
    (a-2*v)/c=(r*j-2)/(s*j^2) := by
  unfold Ray.modulus
  dsimp
  constructor <;> field_simp

theorem affine (c v a b y s : K) (p : s^2=b+a*v-v^2)
    (hc : c≠0) (hs : s≠0) (hy : y≠0) :
    let u := s*y-v
    (u^2+a*u-b)/(c*u+c*v)=(s/c)*(y-y⁻¹)+(a-2*v)/c := by
  dsimp
  rw [(translate c v a b y s p).1,(translate c v a b y s p).2]
  field_simp

theorem divisibility {n q j u t : ℤ} (h : q ∣ n) (e : q ∣ u-t) (a i : ℕ) :
    q^a ∣ j*n^(a-i)*(u-t)^i := by
  rw [mul_assoc]
  apply dvd_mul_of_dvd_right
  apply dvd_trans (pow_dvd_pow q (show a ≤ a-i+i by omega))
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd h _) (pow_dvd_pow_of_dvd e _)

theorem filtered {i j r l : ℚ} (h : l ≤ i) (p : 4*(i-l) ≤ r) (alpha : ℚ)
    (a : alpha ≤ 1) : j-r+alpha*(i-l) ≤ j := by
  nlinarith

end BitRace.Mid

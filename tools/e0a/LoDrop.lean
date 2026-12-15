import LoRate
namespace BitRace.Low

/-- 最小解中非零两个向量的长度比有界。 -/
theorem ratio {x y z k : ℝ} (hx : 1≤x) (hy : x≤y) (hz : y≤z)
    (_hk : k≤x^2+y^2) (hb : k*(x*y-1)≤x^2+y^2)
    (hc : y*z≤x^2+k) : y<3*x := by
  by_contra! h
  have m : 0≤x*y-1 := by nlinarith
  have t : y^2-x^2≤k := by nlinarith
  have e := (mul_le_mul_of_nonneg_right t m).trans hb
  have a : y^2-x^2≥5*y/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤y+3*x-5/2 by linarith),sq_nonneg (x-1)]
  have b : x*(y^2-x^2)≥5*y/2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left b (show 0≤y by linarith)]

theorem bound {x y z k : ℝ} (hx : 1≤x) (hy : x≤y) (hz : y≤z)
    (hk : k≤x^2+y^2) (hb : k*(x*y-1)≤x^2+y^2)
    (hc : y*z≤x^2+k) : k≤8 := by
  have r := ratio hx hy hz hk hb hc
  by_cases h : x*y<2
  · nlinarith
  have u : x^2+y^2≤4*(x*y) := by nlinarith
  by_contra! g
  nlinarith [mul_pos (sub_pos.mpr g) (show 0<x*y-1 by linarith)]

theorem fifthGap {R : Type*} [CommRing R] (z : R) :
    (z^2-1+z)-(z^2-1-z)=2*z := by ring

theorem smallCap (x : ℝ) (u : x≤1/3) :
    x*(1-x)/2 ≤ 1/9 := by linarith [band x (1/3) u (by norm_num)]

theorem imagBound {x y k : ℝ} (hx : 1≤x) (hy : x≤y) (hk : k≤8)
    (h : y^2 ≤ x^2+k) (him : (4/5:ℝ) * (x*y) ≤ y^2-x^2+k) :
    x^2≤20 ∧ y^2≤28 := by
  constructor <;> nlinarith

theorem divided {R : Type*} [CommRing R] [IsDomain R] (a x y : R)
    (ha : a≠0) (h : (1+a*x)*(1+a*y)=1+a^4) :
    ∃ k, x+y=a*k ∧ x*y=a^2-k := by
  refine ⟨a^2-x*y, mul_left_cancel₀ ha ?_, by ring⟩
  linear_combination h

theorem discriminant {R : Type*} [CommRing R] (a x y k : R)
    (h : x+y=a*k) (j : x*y=a^2-k) :
    (x-y)^2=a^2*(k^2-4)+4*k := by
  linear_combination (x+y+a*k)*h-4*j

end BitRace.Low

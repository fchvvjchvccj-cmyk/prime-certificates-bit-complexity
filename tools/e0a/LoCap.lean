import LoLift
namespace BitRace.Low

/-- m=2 时双层的两个旗标各至多一，还要扣掉另半纤维。 -/
theorem second (x y : ℝ) (a : x≤1) (b : y≤1) :
    (x+y)/4-1/6≤2/6 := by linarith

/-- 单层窗口的严格缺口。 -/
theorem first (A u : ℝ) (ha : A≤1.468) (hu : 1<u) :
    (A*u-2)/(2*(u^2-1)) < 0.1605 := by
  have p : 0 < 2*(u^2-1) := by nlinarith
  apply (div_lt_iff₀ p).mpr
  nlinarith [sq_nonneg (321*u-734)]

theorem cube {R : Type*} [CommRing R] (t w : R) (e : w^2+w+1=0) :
    ((1-w)*t)^4=(3*t^2)^2*w^2 := by
  linear_combination ((w^2-5*w+1)*t^4)*e

theorem linearThreshold (n r v : ℝ)
    (h : (0.10009-1/12)*n < 2*0.8454+(0.10009+1/6)*r+(2*0.10009-0.0763)*v)
    (pos : 0≤v) (cap : 10*v≤n) : (0.10009+1/6)*r > 0.00436*n-1.6908 := by
  linarith

end BitRace.Low

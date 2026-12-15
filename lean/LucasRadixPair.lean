import LucasRadixBack

/-! 令 v=3y，二进制每一位的两个平方无依赖，也不需要做短除法。 -/
namespace LucasRadix
variable {R : Type} [CommRing R]

theorem parallelSq (x y : R) (n : x^2-3*y^2=1) :
    2*x^2-1=x^2+3*y^2 ∧ (x+3*y)^2-4*x^2+3=3*(2*x*y) := by
  constructor
  · linear_combination n
  · linear_combination -3*n

theorem parallelNorm (x v : R) (n : 3*x^2-v^2=3) :
    3*(2*x^2-1)^2-((x+v)^2-4*x^2+3)^2=3 := by
  rw [show (x+v)^2-4*x^2+3=2*x*v by linear_combination -n]
  linear_combination 4*x^2*n

theorem digit (x v : R) :
    3*(-2*x-v)^2-(-3*x-2*v)^2=3*x^2-v^2 := by ring

theorem signSeven (x : R) :
    sine x 7 = (x^2*(x^2)^2-5*(x^2)^2+6*x^2-1) := by
  simp only [sine]; ring

theorem squarePair (x y : R) (n : x^2-3*y^2=1) :
    (x*(16*(x^2)^2-20*x^2+5))^2-3*(y*(16*(x^2)^2-12*x^2+1))^2=1 := by
  linear_combination (16*(x^2)^2-12*x^2+1)^2*n

theorem contract (a b : ℤ) (h : 7 ∣ a-b) :
    7*(a-b) ∣ (a^7-7*a^5+14*a^3-7*a)-(b^7-7*b^5+14*b^3-7*b) := by
  obtain ⟨t,r⟩ := h
  rw [show a=b+7*t by omega]
  use b^6 + 21*b^5*t + 245*b^4*t^2 + 1715*b^3*t^3 + 7203*b^2*t^4 +
      16807*b*t^5 + 16807*t^6 - (5*b^4 + 70*b^3*t + 490*b^2*t^2 +
      1715*b*t^3 + 2401*t^4) + 2*(3*b^2+21*b*t+49*t^2)-1
  ring

end LucasRadix

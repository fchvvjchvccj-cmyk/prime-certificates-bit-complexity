import RaceGaussScalar

/-! 在三个辅助素数处核验七次根与雅可比积的局部赋值。 -/
namespace BitRace.Gauss

def value (l : ℕ) (r : ℤ) (a b c d e f : ℤ) (k : ℕ) :=
  let w := a+r*(b+r*(c+r*(d+r*(e+r*f))))
  w%(l:ℤ)^k=0 ∧ w%(l:ℤ)^(k+1)≠0

def row (l : ℕ) (r a b c d e f : ℤ) (u v w : ℕ) :=
  r%l≠1 ∧ (r^7-1)%(l:ℤ)^11=0 ∧
  value l r a b c d e f u ∧ value l (r^2) a b c d e f v ∧
  value l (r^4) a b c d e f w

instance (l : ℕ) (r a b c d e f : ℤ) (u v w : ℕ) : Decidable (row l r a b c d e f u v w) := by
  unfold row value
  infer_instance

theorem rows :
    row 29 3440828276081012 (-3578) (-3290) (-3612) 168 (-861) (-2912) 3 0 1 ∧
    row 43 405811581574712258 13726 10612 12110 7609 10892 6734 4 2 5 ∧
    row 71 161085915851452474029 (-25334) (-36890) (-15890) (-48489) (-36372) (-34328) 2 5 4 :=
  by decide +kernel

theorem determinants :
    (1:ℤ)^3+(-5)^3+(-3)^3-3*1*(-5)*(-3)= -196 ∧
    (3:ℤ)^3+(-1)^3+5^3-3*3*(-1)*5=196 ∧
    (-1:ℤ)^3+5^3+3^3-3*(-1)*5*3=196 :=
  by decide +kernel

end BitRace.Gauss

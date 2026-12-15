import BitRace.DigitRace

/-! Integer Newton lifting. A possible integer root and the
inverse of the derivative keep doubling their precision together. -/
namespace BitRace.DigitClass.Lifting

structure Poly3 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Poly3

def atX (f : Poly3) (x : ℤ) := ((f.a*x+f.b)*x+f.c)*x+f.d
def slope (f : Poly3) (x : ℤ) := (3*f.a*x+2*f.b)*x+f.c

structure Point where
  r : ℤ
  z : ℤ

variable {f : Poly3} {m x y z : ℤ} {p : Point}

def Good (f : Poly3) (x m : ℤ) (p : Point) :=
  m ∣ x-p.r ∧ m ∣ p.z*f.slope p.r-1

def jump (f : Poly3) (m : ℤ) (p : Point) : Point :=
  let r := (p.r-p.z*f.atX p.r)%(m^2)
  ⟨r, (p.z*(2-p.z*f.slope r))%(m^2)⟩

theorem change (f : Poly3) (h : m ∣ x-y) : m ∣ f.atX x-f.atX y := by
  have e : f.atX x - f.atX y = (x-y)*(f.a*(x^2+x*y+y^2)+f.b*(x+y)+f.c) := by
    unfold atX
    ring
  rw [e]
  exact dvd_mul_of_dvd_left h _

theorem change_slope (f : Poly3) (h : m ∣ x-y) : m ∣ f.slope x-f.slope y := by
  have e : f.slope x - f.slope y = (x-y)*(3*f.a*(x+y)+2*f.b) := by unfold slope;ring
  rw [e]
  exact dvd_mul_of_dvd_left h _

theorem closer (root : f.atX x = 0) (h : Good f x m p) :
    m^2 ∣ x-(p.r-p.z*f.atX p.r) := by
  have e : x-(p.r-p.z*f.atX p.r) =
      -((x-p.r)*(p.z*f.slope p.r-1)) -
        (x-p.r)^2*(p.z*(f.a*(x+2*p.r)+f.b)) := by
    unfold atX slope at *
    linear_combination p.z*root
  rw [e]
  have d := mul_dvd_mul h.1 h.2
  rw [← pow_two] at d
  exact dvd_sub (dvd_neg.mpr d) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h.1 _) _)

theorem keep (h : m ∣ z*f.slope y-1) (le : m ∣ x-y) :
    m^2 ∣ (z*(2-z*f.slope x))%(m^2)*f.slope x-1 := by
  have now : m ∣ z*f.slope x-1 := by
    rw [show z*f.slope x-1 = (z*f.slope y-1)+z*(f.slope x-f.slope y) by ring]
    exact dvd_add h (dvd_mul_of_dvd_right (f.change_slope le) _)
  let w := z*(2-z*f.slope x)
  have modEq := Int.modEq_iff_dvd.mp (Int.mod_modEq w (m^2))
  have e : w%(m^2)*f.slope x-1 = -((z*f.slope x-1)^2) - (w-w%(m^2))*f.slope x := by
    unfold w
    ring
  rw [e]
  exact dvd_sub (dvd_neg.mpr (pow_dvd_pow_of_dvd now _)) (dvd_mul_of_dvd_left modEq _)

theorem Good.next (h : Good f x m p) (root : f.atX x = 0) :
    Good f x (m^2) (f.jump m p) := by
  have left : m^2 ∣ x-(f.jump m p).r := by
    let v := p.r-p.z*f.atX p.r
    change m^2 ∣ x-v%(m^2)
    rw [show x-v%(m^2) = x-v+(v-v%(m^2)) by ring]
    exact dvd_add (closer root h) (Int.modEq_iff_dvd.mp (Int.mod_modEq v (m^2)))
  have low : m ∣ x-(f.jump m p).r := (dvd_pow_self m (by decide : 2 ≠ 0)).trans left
  have step : m ∣ (f.jump m p).r-p.r := by
    rw [show (f.jump m p).r-p.r = (x-p.r)-(x-(f.jump m p).r) by ring]
    exact dvd_sub h.1 low
  exact ⟨left,keep h.2 step⟩

end Poly3
end BitRace.DigitClass.Lifting

import LucasRadix
/-! 反向恢复只在分母可逆时读出，行列式关系本身不做除法。 -/
namespace LucasRadix
open LucasTwoGate
variable {R : Type} [CommRing R]

def sine (t : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n+2 => t*sine t (n+1)-sine t n

theorem alt (x u : R) (a : x*u=1) (n : ℕ) :
    x^n-u^n=(x-u)*sine (x+u) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sine]
  | one => simp [sine]
  | more n i j =>
    rw [sine,mul_sub,mul_left_comm (x-u) (x+u),←j,←i,pow_succ,pow_succ,pow_succ,pow_succ]
    linear_combination (u^n-x^n)*a

theorem back (x u y v : R) (a : x*u=1) (b : y*v=1) (n : ℕ) :
    2*(x*y)^n+2*(u*v)^n-(x^n+u^n)*(y^n+v^n)=
    (2*(x*y+u*v)-(x+u)*(y+v))*sine (x+u) n*sine (y+v) n := by
  rw [mul_pow,mul_pow]
  calc
    _=(x^n-u^n)*(y^n-v^n) := by ring
    _=_ := by rw [alt x u a,alt y v b];ring

theorem remainder (z w : R) :
    P z=((z+w)^2-(z+w)-z*w-2)*z+(1+z*w-(z+w)*(z*w)) := by
  unfold P;ring

theorem unique (z w : R) (h : P z=0) :
    P z+P w= -((z+w)^2-(z+w)-z*w-2)*(2*z-(z+w)) := by
  unfold P at *
  linear_combination 2*h

theorem recover {F : Type} [Field F] (t s j k m : F)
    (h : j= -k*((2*t-s)*m)) (a : j≠0) (b : (2:F)≠0) :
    k*m≠0 ∧ t=(s-j/(k*m))/2 := by
  have u : k*m≠0 := by
    intro v
    apply a
    rw [h,show -k*((2*t-s)*m)= -(k*m)*(2*t-s) by ring,v]
    ring
  refine ⟨u,?_⟩
  rw [ne_eq,mul_eq_zero,not_or] at u
  field_simp [u.1,u.2]
  linear_combination h

end LucasRadix

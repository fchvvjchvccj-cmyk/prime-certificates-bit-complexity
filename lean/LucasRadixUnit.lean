import LucasRadixBack
/-! 非约化环上的消元。无需假设两根之差可逆。 -/
namespace LucasRadix
open LucasTwoGate
variable {R : Type} [CommRing R]

theorem resultant (s r k c z : R) (a : k=s^2-s-r-2) (b : c=1+r-s*r)
    (q : k^2*r+k*c*s+c^2=0) (u : IsUnit k) (h : k*z+c=0) :
    z^2-s*z+r=0 ∧ P z=0 := by
  have v : k^2*(z^2-s*z+r)=0 := by
    linear_combination q+(k*z-c-k*s)*h
  have p : z^2-s*z+r=0 := (u.pow 2).mul_left_cancel (by rw [v,mul_zero])
  refine ⟨p,?_⟩
  rw [a,b] at h
  unfold P
  linear_combination h+(z+s-1)*p

theorem pull (s r a b m t z : R)
    (d : s^2-4*r=(a^2-4)*(b^2-4)*m^2)
    (h : 2*z-s=(2*t-a*b)*m) (hz : z^2-s*z+r=0)
    (u : IsUnit (2*m)) : t^2-a*b*t+a^2+b^2-4=0 := by
  apply (u.pow 2).mul_left_cancel
  rw [mul_zero]
  linear_combination 4*hz+d-(2*z-s+(2*t-a*b)*m)*h

theorem choose (a b s j k c m t z : R) (h : j=k*s+2*c)
    (e : (2*t-a*b)*(k*m)= -j) (f : k*z+c=0) (u : IsUnit k) :
    2*z-s=(2*t-a*b)*m := by
  apply u.mul_left_cancel
  linear_combination 2*f-e+h

end LucasRadix

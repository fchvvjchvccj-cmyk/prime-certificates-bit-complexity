import StarAll

/-! 用头三项作八次除以六次的精确商，低位只用绝对高度。 -/
namespace BitRace.Star

theorem division (s A C D p r t : ℤ) (h : p^2=3+2*r) :
    let F := A*s^2+(C-A*p)*s+(D-C*p+A*(3+r-t))
    let T := s^6+p*s^5+(r+t)*s^4
    (A*s^8+C*s^7+D*s^6)-F*T =
      -((C-A*p)*(r+t)+(D-C*p+A*(3+r-t))*p)*s^5-
      (D-C*p+A*(3+r-t))*(r+t)*s^4 := by
  dsimp only
  linear_combination A*s^6*h

theorem tail {s N F T : ℤ} (big : 1000000 ≤ s)
    (R : ℤ) (h : N-F*T=R) (b : |R|≤10000*s^5) :
    20 * |N-F*T| ≤ s^6 := by
  rw [h]
  linarith [show 0 ≤ s^5 by positivity,mul_le_mul_of_nonneg_right big (show 0 ≤ s^5 by positivity)]

theorem equal {s N F a b c I J K x y z : ℤ} (big : 1000000 ≤ s)
    (form : N=x*y*z) (upper : N≤21*s^8)
    (low : 9*s^6≤10*(I*J*K)) (err : |N-F*(I*J*K)|≤10000*s^5)
    (lx : 240*s^2≤x) (ly : 240*s^2≤y) (lz : 240*s^2≤z)
    (hx : |x-a*I|≤1) (hy : |y-b*J|≤1) (hz : |z-c*K|≤1) :
    a*b*c=F := by
  have e := roundProduct (show 4≤240*s^2 by nlinarith) lx ly lz hx hy hz
  rw [←form,show a*I*(b*J)*(c*K)=a*b*c*(I*J*K) by ring] at e
  exact (nearest (by omega) low upper (tail big _ rfl err) e).1

theorem first {s p r t : ℤ} (m : s%8=0) (u : r=3 ∨ r= -1) :
    (6*(s^2-p*s+1+r-t)+2)%8=(2-6*t)%8 ∧
    (6*(s^2-p*s+1+r-t)+2)%3=2 ∧
    (20*(s^2-p*s+1+r-t)+2)%4=2 := by
  have e : s=8*(s/8) := by omega
  have z : s^2-p*s=8*((s-p)*(s/8)) := by linear_combination (s-p)*e
  omega

theorem last {s p r t : ℤ} (m : s%2=0) (u : r=3 ∨ r= -1)
    (v : t%2=1) :
    (s^2+(4-p)*s+(10-4*p+(3+r-t)))%2=1 := by
  have e : s=2*(s/2) := by omega
  have z : s^2+(4-p)*s=2*((s+4-p)*(s/2)) := by linear_combination (s+4-p)*e
  omega

end BitRace.Star

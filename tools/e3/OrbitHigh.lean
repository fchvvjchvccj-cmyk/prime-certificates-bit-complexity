import tools.e3.OrbitLow
namespace BitRace.OrbitGrid
set_option maxHeartbeats 1500000

def branch (m l u v H B L z T : ℚ) :=
  z*(H-m*u-l*v)-(l*u*z^2+m*v)/2+T*(2+u+v)*(m+l*z)
  -B*(m+l)*T^2/2-L*((1+z)*T-T^2)

def gain (m l u c L z J : ℚ) :=
  J*(1+u)*(m+l*z)-c*l*J^2/2-J*L

theorem join (m d q u c A D z J : ℚ) :
    gain m q u c A z J+gain d q u c D z J =
    gain (m+d) (2*q) u c (A+D) z J := by
  unfold gain
  ring

def joint (p q t u w H B : ℚ) :=
  (p+2*q-t)*(1+u/2-B/8)+(H-p*u)+(2-w)*q-t-u*q-B*q/2

theorem together {p q t u v w H B m d A D L K : ℚ}
    (size : B=5+2*u+v+w)
    (mass : L+K=q*B) (deg : m+d=p+2*q-t)
    (height : H+q*(3+2*u+v)-t*(1+u) ≤ A+D) :
    joint p q t u w H B ≤
    branch m q u v A B L 1 (1/2)+branch d q u (1+w) D B K 1 (1/2) := by
  unfold branch joint
  rw [← deg]
  linarith only [height, mass, congrArg (q*·) size, congrArg (u*·) deg]

theorem one {p q t u v w H B : ℚ} (hq : 0 ≤ q) (scale : v ≤ 1+w)
    (size : B=5+2*u+v+w) :
    joint p q t u w H B ≤
    branch (p+2*q-t) (2*q) u v (H+q*(3+2*u+v)-t*(1+u)) B (q*B) 1 (1/2) := by
  unfold branch joint
  linarith only [mul_le_mul_of_nonneg_left scale hq,congrArg (q*·) size]

theorem high {p q t u w H B : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (tu : t ≤ 2*q) (hu : 3/10 ≤ u) (hw : u+w ≤ 229/320)
    (hb : B ≤ 13/2) (ht : t-q ≤ H-p*u) :
    27/80*p-949/320*q ≤ joint p q t u w H B := by
  unfold joint
  have hm : 0 ≤ p+2*q-t := by linarith
  linarith only [tu,ht,mul_le_mul_of_nonneg_left hu hm,
    mul_le_mul_of_nonneg_left hw hq,mul_le_mul_of_nonneg_left hb hm,
    mul_le_mul_of_nonneg_left hb hq]

theorem large {p q t u w H B : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (tu : t ≤ 2*q) (hu : 3/10 ≤ u) (hw : u+w ≤ 229/320)
    (hb : B ≤ 13/2) (ht : t-q ≤ H-p*u) (ratio : 9*q ≤ p) :
    23/320*q ≤ joint p q t u w H B := by
  linarith only [ratio, high hp hq tu hu hw hb ht]

end BitRace.OrbitGrid

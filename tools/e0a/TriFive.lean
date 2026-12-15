import TriEnd

/-! 合数块的第二个整数。只在求得全部整根后复核真正的约数。 -/
namespace BitRace.Tri

def quint (m H u R E c d k : ℤ) :=
  c*u*k^5-c*u^3*E*k^4+(2*c*u^5*R-m*H)*k^3-m*u^2*R*k^2+
    d*u*(2*c*u^3*k-m)^2

theorem group {H u R E c d k x v : ℤ} (sg : v^2=1)
    (core : c*(u^2*(2*H+E)-k)*u-d*u*x^2=v*x*(u^2*R+k*H)) :
    let D := 2*c*u^3-v*x*k
    let m := k*D
    m*H-2*c*u^5*R = -D*u^2*R-c*u^3*k*E+c*u*k^2+d*u*k*x^2 ∧
    quint m H u R E c d k=0 := by
  dsimp only
  constructor
  · linear_combination k*core
  · unfold quint
    linear_combination -k^4*core+d*u*x^2*k^4*sg

theorem unique {H x y t : ℤ} (a : 2*|x*H-t|<H) (b : 2*|y*H-t|<H) :
    x=y := by
  have u := abs_lt.mp (show |2*(x*H-t)|<H by rw [abs_mul];norm_num;exact a)
  have v := abs_lt.mp (show |2*(y*H-t)|<H by rw [abs_mul];norm_num;exact b)
  have z := gap (H:=H) (v:=x-y) (by omega) (by linarith) (by linarith)
  omega

theorem nonzero {u c k x v : ℤ} (odd : (c*u^3)%2=1)
    (ek : k%4=2) (ev : x%2=0) :
    k*(2*c*u^3-v*x*k)≠0 := by
  have a : k=2*(k/2) := by omega
  have b : x=2*(x/2) := by omega
  have f : v*x*k=4*(v*(x/2)*(k/2)) := by
    linear_combination v*x*a+2*v*(k/2)*b
  rw [mul_ne_zero_iff,f,mul_assoc 2]
  constructor <;> omega

end BitRace.Tri

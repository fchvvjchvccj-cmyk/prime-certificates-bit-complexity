import Mathlib

/-! 三次坐标变换及分裂、惰性两种方向的符号。 -/
namespace BitRace.Triad
variable {K : Type*} [Field K] {x w t y a c : K}

def turn (x : K) := -1-x⁻¹
def ratio (w x : K) := (x-w)/(x-w^2)

theorem rotate (hw : w^2+w+1=0) (hx : x≠0) :
    ratio w (turn x)=w*ratio w x := by
  have wc : w^3=1 := by linear_combination (w-1)*hw
  have wn : w≠0 := by intro h; simp [h] at wc
  have e : turn x-w=w^2*(x-w)/x := by
    unfold turn
    field_simp
    linear_combination -x*hw + wc
  have f : turn x-w^2=w*(x-w^2)/x := by
    unfold turn
    field_simp
    linear_combination -x*hw + wc
  unfold ratio
  rw [e,f,div_div_div_cancel_right₀ hx,sq w,mul_assoc w w,
      mul_div_assoc, mul_div_mul_left _ _ wn]

theorem ratioCube (hw : w^2+w+1=0)
    (hx : x^3-t*x^2-(t+3)*x-1=0) (nz : x^2+x≠0) :
    ratio w x ^ 3 = (t-3*w)/(t-3*w^2) := by
  have wc : w^3=1 := by linear_combination (w-1)*hw
  have h (v : K) (hv : v^2+v+1=0) (vc : v^3=1) :
      (x-v)^3=(t-3*v)*(x^2+x) := by
    linear_combination hx + 3*x*hv - vc
  have ww : (w^2)^2+w^2+1=0 := by linear_combination w*wc + hw
  have c2 : (w^2)^3=1 := by rw [← pow_mul,mul_comm,pow_mul,wc,one_pow]
  rw [ratio,div_pow,h w hw wc,h _ ww c2,mul_div_mul_right _ _ nz]

theorem splitSign {u : ℕ} (hy : y≠0) (f : y^(3*u+1)=c*y)
    (e : y^3=a) : a^u=c := by
  rw [pow_succ,pow_mul,e] at f
  exact mul_right_cancel₀ hy f

theorem inertSign {u : ℕ} (ha : a≠0) (f : c*y^(3*u)=1)
    (e : y^3=a/a^(3*u-1)) (pos : 0 < u) :
    a^((3*u-2)*u)=c := by
  rw [pow_mul,e,div_pow] at f
  have eq : (a^(3*u-1))^u = a^u*a^((3*u-2)*u) := by
    rw [← pow_mul,← pow_add,show (3*u-1)*u=u+(3*u-2)*u by
      rw [← one_add_mul,show 1+(3*u-2)=3*u-1 by omega]]
  rw [eq,← mul_div_assoc,div_eq_iff (by positivity),one_mul,mul_comm c] at f
  exact (mul_left_cancel₀ (pow_ne_zero u ha) f).symm

theorem binaryForm (hw : w^2+w+1=0) (X Y : K) :
    (X-w*Y)^3=X^3-3*X*Y^2-Y^3-3*X*Y*(X+Y)*w := by
  have wc : w^3=1 := by linear_combination (w-1)*hw
  linear_combination 3*X*Y^2*hw - Y^3*wc

end BitRace.Triad

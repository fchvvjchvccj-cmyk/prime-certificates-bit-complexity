import LucasRayGate

/-! 十三次单位根的三个三次特征周期和一个二次特征周期。 -/
namespace LucasPeriods
variable {K : Type} [Field K] {r w v : K} {p : ℕ}

def A (x : K) := x+x^5+x^8+x^12
def B (x : K) := x^2+x^3+x^10+x^11
def C (x : K) := x^4+x^6+x^7+x^9
def D (x : K) := 2*(x+x^3+x^4+x^9+x^10+x^12)+1
def G (x w v : K) := A x+w*B x+v*C x
def J (w : K) := -4-3*w

theorem periods (h : IsPrimitiveRoot r 13) :
    A r+B r+C r= -1 ∧ D r ^ 2=13 ∧
    A r^2=4+B r+2*C r ∧ B r^2=4+C r+2*A r ∧ C r^2=4+A r+2*B r ∧
    A r*B r=B r-1 ∧ B r*C r=C r-1 ∧ A r*C r=A r-1 := by
  have z := h.pow_eq_one
  have e : A r+B r+C r= -1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (h.ne_one (by decide)))
    unfold A B C
    linear_combination z
  refine ⟨e,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    unfold A B C at e
    simp only [A,B,C,D]
    ring_nf
    simp only [show r^13=1 from z,show r^14=r by rw [show 14=13+1 by decide,pow_succ,z,one_mul],
      show r^15=r^2 from pow_eq_pow_of_modEq (by decide : 15 ≡ 2 [MOD 13]) z,
      show r^16=r^3 from pow_eq_pow_of_modEq (by decide : 16 ≡ 3 [MOD 13]) z,
      show r^17=r^4 from pow_eq_pow_of_modEq (by decide : 17 ≡ 4 [MOD 13]) z,
      show r^18=r^5 from pow_eq_pow_of_modEq (by decide : 18 ≡ 5 [MOD 13]) z,
      show r^19=r^6 from pow_eq_pow_of_modEq (by decide : 19 ≡ 6 [MOD 13]) z,
      show r^20=r^7 from pow_eq_pow_of_modEq (by decide : 20 ≡ 7 [MOD 13]) z,
      show r^21=r^8 from pow_eq_pow_of_modEq (by decide : 21 ≡ 8 [MOD 13]) z,
      show r^22=r^9 from pow_eq_pow_of_modEq (by decide : 22 ≡ 9 [MOD 13]) z,
      show r^23=r^10 from pow_eq_pow_of_modEq (by decide : 23 ≡ 10 [MOD 13]) z,
      show r^24=r^11 from pow_eq_pow_of_modEq (by decide : 24 ≡ 11 [MOD 13]) z]
    first | ring1 | linear_combination e | linear_combination 12*e

theorem jacobi (h : IsPrimitiveRoot r 13) (m : w*v=1) (s : w+v= -1) :
    G r w v*G r v w=13 ∧ G r w v^2=J w*G r v w := by
  obtain ⟨e,_,aa,bb,cc,ab,bc,ac⟩ := periods h
  have ww : w^2=v := by linear_combination w*s-m-s
  have vv : v^2=w := by linear_combination v*s-m-s
  unfold G J
  constructor
  · calc
      _ = A r^2+B r^2+C r^2-A r*B r-B r*C r-A r*C r := by
        linear_combination (B r^2+C r^2)*m+(A r*B r+A r*C r+B r*C r)*s+B r*C r*(ww+vv)
      _ = _ := by rw [aa,bb,cc,ab,bc,ac];linear_combination 2*e
  calc
    _ = A r^2+v*B r^2+w*C r^2+2*w*(A r*B r)+2*v*(A r*C r)+2*(B r*C r) := by
      linear_combination B r^2*ww+C r^2*vv+2*B r*C r*m
    _ = _ := by
      rw [aa,bb,cc,ab,bc,ac]
      linear_combination (2+4*A r+4*B r+4*C r)*s+3*B r*m+3*C r*ww

end LucasPeriods

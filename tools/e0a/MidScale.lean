import MidStep
/-! 任意固定切分下的缩放表示与最高坐标回折。 -/
namespace BitRace.Mid
variable {R : Type*} [CommRing R]

theorem scaled (c x y : R) (a : x=c^6*y) : x^2=c^6*(c^6*y^2) := by rw [a];ring

theorem middle (c b v : R) (a : (c*b)^4+1=(c*b)^2) :
    c^6*b^4*v=c^4*b^2*v-c^2*v := by linear_combination c^2*v*a

theorem high (c b v : R) (a : (c*b)^4+1=(c*b)^2) :
    c^6*b^6*v= -v := by linear_combination v*((c*b)^2+1)*a

theorem carry (c b v : R) (a : (c*b)^4+1=(c*b)^2) :
    c^4*b^4*v=c^2*b^2*v-v := by linear_combination v*a

theorem lift {t u : R} (d e j m : ℕ) (a : (2:R)^m*u^d=t) :
    (2^e*u^j)^d*(2:R)^(m*j)=2^(e*d)*t^j := by
  rw [←a,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm j d]
  ring

end BitRace.Mid

import LucasTwoPrime
/-! 只发送曲线参数。逆必须乘回检查；第二坐标只用于可靠性证明。 -/
namespace LucasTwoWord
open LucasTwoGate
variable {R : Type} [CommRing R] {n s k : ℕ}
def c (a : R) := 1+6*a+3*a^2
def d (a : R) := 1-3*a^2
def e (a : R) := 1+2*a+3*a^2

theorem reconstruct {a h : R} (inv : d a*h=1) :
    (c a*h)^2-3*(e a*h)^2= -2 := by
  have t : c a^2-3*e a^2= -2*d a^2 := by unfold c e d;ring
  rw [mul_pow,mul_pow,←mul_assoc,←sub_mul,t,mul_assoc,←mul_pow,inv]
  ring

theorem encode {u v a : R} (norm : u^2-3*v^2= -2)
    (rel : (u+1)*a=v-1) (unit : IsUnit (u+1)) :
    d a*u=c a ∧ d a*v=e a := by
  have t : u-1=3*a*(v+1) := by
    apply unit.mul_right_cancel
    linear_combination norm - 3*(v+1)*rel
  unfold d c e
  constructor
  · linear_combination t - 3*a*rel
  · linear_combination a*t - rel

theorem sound (gt : 1<n) (odd : n%2=1) (con : n ≡ 1 [MOD 3])
    (shape : ∃ j, n+1=rank s k*(2*j+1))
    (cut : n < (6*rank s k+1)*(rank s k-1))
    (a h : ZMod n) (inv : d a*h=1) (ok : test s k (c a*h)=0) : n.Prime :=
  LucasTwoPrime.sound gt odd con shape cut _ _ (reconstruct inv) ok
end LucasTwoWord

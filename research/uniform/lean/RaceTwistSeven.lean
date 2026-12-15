import RaceTwistOdd

/-! 只检查末端三次式。乘积、立方根以及除法均为证明对象。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Twist
open PlusTrace
variable {R : Type} [CommRing R]

def seed (z : R) := -3*z^2-2
def check (z : R) (j : ℕ) := cubic (V (seed z) (7^j))

theorem reflected (a : R) : V a 7+2=(a+2)*cubic (-a)^2 := by
  have h : V a 7-2=(a-2)*cubic a^2 := traceSeven a
  unfold cubic at *
  linear_combination h

theorem top {z : R} {j : ℕ} (h : check z j=0) : V (seed z) (7^(j+1))=2 := by
  unfold check at h
  have e := traceSeven (V (seed z) (7^j))
  rw [h,zero_pow (by decide : 2≠0),mul_zero,sub_eq_zero] at e
  unfold V at *
  rw [pow_succ,←Inline.compose]
  exact e

def aux (z : R) : ℕ → R
  | 0 => z
  | i+1 => aux z i*cubic (-V (seed z) (7^i))

theorem telescope (z : R) (k : ℕ) : V (seed z) (7^k)+2= -3*(aux z k)^2 := by
  induction k with
  | zero => rw [pow_zero,(start _).2,aux];unfold seed;ring
  | succ k ih =>
    rw [pow_succ,←show V (V (seed z) (7^k)) 7=V (seed z) (7^k*7) from Inline.compose ..,
      reflected,ih,aux,mul_pow,mul_assoc]

theorem recover (u : R) (hu : -3*u^2=4) (two : IsUnit (2:R)) :
    ∃ x : R, 4*x=3*u-2 ∧ x^2+x+1=0 := by
  have unit : IsUnit (4:R) := by rw [show (4:R)=2*2 by ring];exact two.mul two
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp unit
  have e : 4*(b*(3*u-2))=3*u-2 := by rw [←mul_assoc,hb,one_mul]
  refine ⟨_,e,(unit.mul unit).mul_left_cancel ?_⟩
  linear_combination (4*(b*(3*u-2))+3*u+2)*e - 3*hu

theorem oddRecover {z : R} {j : ℕ} (h : V (seed z) (2*j+1)=2) (two : IsUnit (2:R)) :
    ∃ x : R, 4*x=3*(z*W (seed z) j)-2 ∧ x^2+x+1=0 := by
  apply recover _ _ two
  have e := oddSquare (seed z) j
  rw [h] at e
  unfold seed at *
  linear_combination -e

theorem compress {a x z : R} (hx : x^2+x+1=0) (hz : 3*z= -(2*x+1)*a)
    (three : IsUnit (3:R)) : seed z=V a 2 := by
  rw [twice]
  unfold seed
  apply three.mul_left_cancel
  linear_combination -(3*z-(2*x+1)*a)*hz - 4*a^2*hx

theorem conversion {a x z : R} {j : ℕ} (hx : x^2+x+1=0) (hz : 3*z= -(2*x+1)*a)
    (three : IsUnit (3:R)) (ha : cubic (V a (7^j))=0) : check z j=0 := by
  unfold check
  rw [compress hx hz three,show V (V a 2) (7^j)=V (V a (7^j)) 2 by
    unfold V;rw [Inline.compose,mul_comm,Inline.compose],twice]
  rw [show cubic ((V a (7^j))^2-2)= -cubic (V a (7^j))*cubic (-V a (7^j)) by
    unfold cubic;ring,ha,neg_zero,zero_mul]

theorem project (s : R) (j : ℕ) :
    seed (s*W (seed s) j)=V (seed s) (2*j+1) := by
  have e := oddSquare (seed s) j
  unfold seed at *
  linear_combination -e

end BitRace.OrbitEnd.Joint.SumGate.Twist

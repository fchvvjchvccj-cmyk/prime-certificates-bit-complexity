import LucasSparseSelect
import LucasSparseUnit
import LucasDeltaFast
import LucasPivot

/-! 双迹差商在任意交换环的分解，包括对角线。 -/
namespace LucasBraid
open LucasTwoGate BitRace.Hidden LucasDelta LucasDeltaFast
variable {R : Type*} [CommRing R] {x u y v : R}

def front (k : ℕ) (z : R) := timesD (timesD z 2 3) 7 k
def guard (z : R) := D z 7 ^ 2 - 4

theorem pairSum (a : x*u=1) (b : y*v=1) :
    (x*y+u*v)+(x*v+u*y)=(x+u)*(y+v) ∧
    (x*y+u*v)*(x*v+u*y)=(x+u)^2+(y+v)^2-4 := by
  constructor
  · ring
  linear_combination (y^2+v^2-2)*a+(x^2+u^2-2)*b

theorem poly (s t z w : R) (e : z+w=s*t) (f : z*w=s^2+t^2-4) :
    six s (-t)=P z*P w := by
  let a := s*t
  let b := s^2+t^2-4
  let h := a^2-a-b-2
  let g := 1-b*(a-1)
  have r (x y : R) (m : x+y=a) (n : x*y=b) : P x=h*x+g := by
    unfold h g P
    rw [← m,← n];ring
  rw [r z w e f,r w z (by rw [add_comm];exact e) (by rw [mul_comm];exact f)]
  calc
    _ = h^2*b+h*g*a+g^2 := by unfold h g b a six;ring
    _ = _ := by linear_combination -h^2*f-h*g*e

theorem branch (a : x*u=1) (b : y*v=1) :
    six (x+u) (-(y+v))=P (x*y+u*v)*P (x*v+u*y) :=
  poly _ _ _ _ (pairSum a b).1 (pairSum a b).2

theorem minus (z : R) (p : P z=0) : D z 7= -2 := by
  simp only [D];unfold P at p
  linear_combination (z+2)*(z^3-z^2-2*z+1)*p

theorem collide (a : x*u=1) (b : y*v=1)
    (p : P (x*y+u*v)=0) (q : P (x*v+u*y)=0) : guard (x+u)=0 := by
  have j := diff (x+u) (-(y+v)) 7
  rw [fast,branch a b,p,zero_mul,mul_zero] at j
  have e : D (x+u) 7= -D (y+v) 7 := by
    simp only [D] at j ⊢;linear_combination -j
  have h := minus _ p
  have l := minus _ q
  have ax : x*y*(u*v)=1 := by rw [mul_mul_mul_comm,a,b,one_mul]
  have bx : x*v*(u*y)=1 := by rw [mul_mul_mul_comm,a,mul_comm v,b,one_mul]
  rw [traceD ax,mul_pow,mul_pow] at h
  rw [traceD bx,mul_pow,mul_pow] at l
  unfold guard
  rw [traceD a,traceD b] at e
  rw [traceD a]
  linear_combination (x^7+u^7)*e-h-l

end LucasBraid

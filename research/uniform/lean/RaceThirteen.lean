import RaceHexOrbit

/-! 实十三次分圆环的六坐标，恒等式在任意交换环成立。 -/
namespace BitRace.Thirteen
set_option maxHeartbeats 1800000
variable {R : Type*} [CommRing R] {x : R}

def pol (x : R) := x^6+x^5-5*x^4-4*x^3+6*x^2+3*x-1
def a (x : R) := x^2-2
def b (x : R) := x^4-4*x^2+2
def c (x : R) := x^5-5*x^3+5*x
def d (x : R) := x^3-3*x
def e (x : R) := -x^5-x^4+4*x^3+3*x^2-3*x-1

theorem cycle (h : pol x=0) :
    a (a x)=b x ∧ a (b x)=c x ∧ a (c x)=d x ∧ a (d x)=e x ∧ a (e x)=x := by
  unfold pol at h
  unfold a b c d e
  refine ⟨by ring,?_,?_,?_,?_⟩
  · linear_combination (x^2-x-2)*h
  · linear_combination (x^4-x^3-4*x^2+3*x+2)*h
  · linear_combination h
  · linear_combination (x^4+x^3-3*x^2-2*x+1)*h

theorem normT (h : pol x=0) : x*a x*b x*c x*d x*e x= -1 := by
  unfold pol at h
  unfold a b c d e
  linear_combination (-x^14+13*x^12-66*x^10+164*x^8-203*x^6+110*x^4+x^3-15*x^2-3*x-1)*h

def left (x : R) := (a x-2)*(c x-2)*(e x-2)
def right (x : R) := (b x-2)*(d x-2)*(x-2)

theorem pair (h : pol x=0) :
    left x= -3*x^4-3*x^3+12*x^2+6*x-14 ∧
    right x=3*x^4+3*x^3-12*x^2-6*x+1 := by
  unfold pol at h
  unfold left right a b c d e
  constructor
  · linear_combination (-x^6+8*x^4-18*x^2+10)*h
  · linear_combination (x^2-3*x+1)*h

theorem norms (h : pol x=0) :
    left x+right x= -13 ∧ left x*right x=13 ∧ (left x-right x)^2=117 := by
  rw [(pair h).1,(pair h).2]
  unfold pol at h
  refine ⟨by ring,?_,?_⟩
  · linear_combination (-9*x^2-9*x+27)*h
  · linear_combination (36*x^2+36*x-108)*h

theorem second (h : pol x=0) :
    right x^2-left x^2= -78*x^4-78*x^3+312*x^2+156*x-195 := by
  rw [(pair h).1,(pair h).2]
  ring

theorem third (h : pol x=0) :
    ((a x-2)*(d x-2))^3-((b x-2)*(e x-2))^3=
      -169*x^5+195*x^3-650*x^2+936*x+1027 := by
  unfold pol at h
  have t : (b x-2)*(e x-2)=2*x^5-7*x^3+3*x^2+3*x := by
    unfold b e
    linear_combination (-x^3+3*x)*h
  rw [t]
  unfold a d
  linear_combination (-7*x^9+7*x^8+21*x^7-56*x^6+84*x^5+59*x^4-311*x^3-101*x^2+177*x+515)*h

theorem sixth (h : pol x=0) :
    (e x-2)*(d x-2)-(b x-2)*(a x-2)=3*x^5+6*x^4-13*x^3-20*x^2+12*x+7 := by
  unfold pol at h
  unfold a b d e
  linear_combination (-x^2+1)*h

theorem hop {m : ℕ} (h : (x^2-4)^m=x) :
    (x^2-4)^(2*m+1)=(a x)^2-4 := by
  rw [pow_succ,mul_comm 2 m,pow_mul,h]
  unfold a
  ring

theorem delta {z v : R} (u : z*v=1) {m : ℕ}
    (h : (z-v)^(2*m+1)=z^2-v^2) (nz : IsUnit (z-v)) :
    ((z+v)^2-4)^m=z+v := by
  apply nz.mul_right_inj.mp
  rw [show (z+v)^2-4=(z-v)^2 by linear_combination 4*u,←pow_mul]
  rw [pow_succ] at h
  linear_combination h
end BitRace.Thirteen

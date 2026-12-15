import RaceCoupledWindow
import LucasExactSquare

/-! 固定起点。先分开雅可比和的恒等式与局部域上的阶恢复。 -/
namespace BitRace.Gauss
open Coupled OrbitEnd.Joint.SumGate PlusTrace
variable {K : Type} [Field K] {a b c l x y z : K}

theorem jacobi {u v w t J₁ J₂ J₃ J₄ J₅ : K} (hl : l≠0)
    (h₁ : a*a=J₁*u) (h₂ : a*u=J₂*v) (h₃ : a*v=J₃*w)
    (h₄ : a*w=J₄*t) (h₅ : a*t=J₅*b) (h : a*b=l) :
    J₁*J₂*J₃*J₄*J₅=a^7/l := by
  rw [eq_div_iff hl,←h]
  calc
    _ = a*(J₁*(J₂*(J₃*(J₄*(J₅*b))))) := by ring
    _ = a^7 := by
      rw [←h₅,mul_left_comm J₄,←h₄,mul_left_comm J₃,mul_left_comm J₃ a,←h₃]
      linear_combination -a^4*J₁*h₂ - a^5*h₁

theorem frobenius {e : ℕ} (hl : l≠0) (h : a*b=l)
    (f : a^(14*e)=c*b*a) (leg : l^(7*e)=x*l) (sq : x^2=1) :
    (a^14/l^7)^e=x*c := by
  rw [div_pow,←pow_mul,←pow_mul,f,leg,div_eq_iff (by
    rw [←leg];exact pow_ne_zero _ hl)]
  rw [←h]
  linear_combination -c*a*b*sq

theorem select {e : ℕ} (hi : a^e=x*c) (hj : b^e= -y)
    (hx : x^2=1) (hy : y^7=1) :
    (a^2*b^7)^e= -(c^2) := by
  rw [mul_pow,pow_right_comm a,pow_right_comm b,hi,hj,mul_pow,hx,one_mul,
    show (-y)^7= -(y^7) by ring,hy];ring

theorem primitive (two : (2:K)≠0) (hz : IsPrimitiveRoot z 7) :
    orderOf (-(z^2))=14 := by
  have top : (-(z^2))^14=1 := by
    rw [show (-(z^2))^14=(z^7)^4 by ring,hz.pow_eq_one,one_pow]
  have no : ¬orderOf (-(z^2)) ∣ 7 := by
    intro h
    have e := orderOf_dvd_iff_pow_eq_one.mp h
    rw [show (-(z^2))^7= -((z^7)^2) by ring,hz.pow_eq_one,one_pow] at e
    apply two;linear_combination -e
  have no2 : ¬orderOf (-(z^2)) ∣ 2 := by
    intro h
    have e := orderOf_dvd_iff_pow_eq_one.mp h
    rw [show (-(z^2))^2=z^4 by ring] at e
    have f := orderOf_dvd_of_pow_eq_one e
    rw [←hz.eq_orderOf] at f;contradiction
  have h := orderOf_dvd_of_pow_eq_one top
  have le := Nat.le_of_dvd (by decide : 0<14) h
  generalize orderOf (-(z^2))=i at *
  interval_cases i <;> first | rfl | contradiction

theorem exact {m s k : ℕ} (two : (2:K)≠0) (hz : IsPrimitiveRoot z 7)
    (h : x^(m*(2^s*7^k))= -(z^2)) :
    orderOf (x^m)=2^(s+1)*7^(k+1) := by
  rw [pow_mul] at h
  have a := primitive two hz
  rw [←h,restore (by positivity) _] at a
  · rw [a,pow_succ,pow_succ];ring
  intro p hp dv
  rcases hp.dvd_mul.mp dv with u|u
  · exact (hp.dvd_of_dvd_pow u).trans (by decide : 2 ∣ 14)
  · exact (hp.dvd_of_dvd_pow u).trans (by decide : 7 ∣ 14)

theorem compose (h : x*y=1) (m d : ℕ) :
    powerSum (powerSum (x+y) 1 m) 1 d=powerSum (x+y) 1 (m*d) := by
  have v : (1:K)^2=x*y := by rw [h,one_pow]
  rw [explicit rfl v,explicit rfl v,explicit rfl (show (1:K)^2=x^m*y^m by
    rw [←mul_pow,h,one_pow,one_pow]),pow_mul,pow_mul]

theorem double {R : Type} [CommRing R] (a b c : R) :
    let p := c*c
    let q := b*(a+2*c)
    let r := a*(a-b)
    let s := (a+b-2*c)*(b+2*c)
    (r+q-p,2*q-p,s-q+7*p) =
      (a^2+2*b*c-c^2,2*a*b+4*b*c-c^2,b^2+2*a*c-2*b*c+3*c^2) := by
  have h := LucasExactSquare.exactFour (-1:R) 2 1 a b c
  dsimp at h ⊢
  convert h using 1 <;> ext <;> ring

end BitRace.Gauss

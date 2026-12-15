import RaceRadixPair

/-! 两条数列的公共七倍更新，以及高阶证书的逐层下降。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Radix
open Twist PlusTrace
variable {R : Type} [CommRing R]

theorem times (r i : ℕ) : X R (r*i)=V (X R r) i := (Inline.compose ..).symm

theorem twiceU (two : IsUnit (2:R)) (r : ℕ) :
    U R (r*2)=X R r*U R r := by
  apply two.mul_left_cancel
  rw [mul_two]
  linear_combination (add two r r).2

theorem recU (two : IsUnit (2:R)) (r i : ℕ) :
    U R (r*(i+2))=X R r*U R (r*(i+1))-U R (r*i) := by
  have norm := (add two r r).1
  rw [←mul_two,times,twice] at norm
  rw [show r*(i+2)=r+(r+r*i) by ring,show r*(i+1)=r+r*i by ring]
  have f := add two r (r*i)
  apply two.mul_left_cancel
  apply two.mul_left_cancel
  linear_combination 2*(add two r (r+r*i)).2 - X R r*f.2 + U R r*f.1 - U R (r*i)*norm

theorem triple (two : IsUnit (2:R)) (r : ℕ) :
    X R (r*3)=X R r*((X R r)^2-3) ∧ U R (r*3)=U R r*((X R r)^2-1) := by
  constructor
  · rw [times,show V (X R r) 3= X R r*V (X R r) 2 - V (X R r) 1 from Inline.recurrence _ 1,
      twice,(start _).2];ring
  · have e := recU two r 1
    rw [mul_one,show 1+1=2 from rfl,twiceU two] at e
    linear_combination e

theorem seven (two : IsUnit (2:R)) (r : ℕ) :
    let x := X R r
    let y := U R r
    let t := x^2
    X R (r*7)=x*(t^3-7*t^2+14*t-7) ∧ U R (r*7)=y*(t^3-5*t^2+6*t-1) := by
  dsimp only
  constructor
  · rw [times]
    have e := traceSeven (X R r)
    unfold cubic at e
    linear_combination e
  · have e₁ := recU two r 1
    have e₂ := recU two r 2
    have e₃ := recU two r 3
    have e₄ := recU two r 4
    have e₅ := recU two r 5
    rw [mul_one] at e₁
    linear_combination e₅ + X R r*e₄ + ((X R r)^2-1)*e₃ +
      ((X R r)^3-2*X R r)*e₂ + ((X R r)^4-3*(X R r)^2+1)*e₁ +
      ((X R r)^5-4*(X R r)^3+3*X R r)*twiceU two r

def down (z : R) := -z*cubic (-seed z)

theorem next (z : R) : seed (down z)=V (seed z) 7 := by
  have e := reflected (seed z)
  unfold down seed at *
  linear_combination -e

theorem descent (z : R) (j : ℕ) : Twist.check (down z) j=Twist.check z (j+1) := by
  unfold Twist.check
  rw [next,pow_succ']
  unfold V
  rw [Inline.compose]

theorem oddStep (z : R) (i j : ℕ) :
    V (seed (z*W (seed z) i)) j=V (seed z) ((2*i+1)*j) := by
  rw [project]
  exact Inline.compose ..

end BitRace.OrbitEnd.Joint.SumGate.Radix

import RaceTwistAudit

/-! 负五为初迹，奇模数上不约去判别式 21。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Radix
open Twist PlusTrace
variable {R : Type} [CommRing R]

def U (R : Type) [CommRing R] : ℕ → R
  | 0 => 0
  | 1 => 1
  | i+2 => -5*U R (i+1)-U R i

abbrev X (R : Type) [CommRing R] (i : ℕ) := V (-5:R) i

theorem recX (i : ℕ) : X R (i+2)= -5*X R (i+1)-X R i := Inline.recurrence ..

theorem first (two : IsUnit (2:R)) (i : ℕ) :
    2*X R (i+1)= -5*X R i+21*U R i ∧ 2*U R (i+1)=X R i-5*U R i := by
  induction i with
  | zero =>
    simp only [X,(start _).1,(start _).2,U]
    constructor <;> ring
  | succ i ih =>
    rw [recX,U]
    constructor <;> apply two.mul_left_cancel
    · linear_combination -5*ih.1 - 21*ih.2
    · linear_combination -ih.1 - 5*ih.2

theorem add (two : IsUnit (2:R)) (i j : ℕ) :
    2*X R (i+j)=X R i*X R j+21*U R i*U R j ∧
    2*U R (i+j)=X R i*U R j+U R i*X R j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [X,U,(start _).1,mul_comm]
  | one =>
    simp only [X,(start _).2,U,mul_one]
    have h := first two i
    constructor
    · linear_combination h.1
    · linear_combination h.2
  | more j h g =>
    rw [←Nat.add_assoc i j 2,recX,recX j,U,U]
    constructor
    · linear_combination -5*g.1 - h.1
    · linear_combination -5*g.2 - h.2

theorem scalar (two : IsUnit (2:R)) (j : ℕ) : 2*W (-5:R) j=X R j-7*U R j := by
  induction j with
  | zero => simp [W,X,U,(start _).1]
  | succ j h =>
    rw [W]
    change 2*(X R (j+1)-_)=_
    have g := first two j
    apply two.mul_left_cancel
    linear_combination -2*h + g.1 + 7*g.2

theorem finish (two : IsUnit (2:R)) (q b : ℕ) :
    8*W (-5:R) (q+b)=X R q*(2*X R b-7*(2*U R b))+
      U R q*(21*(2*U R b)-7*(2*X R b)) := by
  have g := add two q b
  linear_combination 4*scalar two (q+b) + 2*g.1 - 14*g.2

end BitRace.OrbitEnd.Joint.SumGate.Radix

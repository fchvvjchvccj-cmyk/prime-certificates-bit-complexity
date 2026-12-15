import LucasReal

/-! 程序中的两层共享、负方向折回、实子环双乘积更新。 -/
namespace LucasSpan
open BitRace.Hidden
variable {A : Type} [CommRing A]

theorem derivative (k : ℕ) :
    Polynomial.derivative (D (Polynomial.X : Polynomial ℤ) k)=
    (k:Polynomial ℤ)*F Polynomial.X k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [D,F]
  | one => simp [D,F]
  | more k a b =>
    rw [D,map_sub,Polynomial.derivative_mul,Polynomial.derivative_X,b,a,
      expr Polynomial.X (k+1),recur Polynomial.X k]
    push_cast
    ring

theorem nine (x : A) :
    let s := x^2
    let t := s^2-4*s
    D x 9=x*(t^2-t*s+7*t-2*s+9) ∧ F x 9=t^2+t*s+3*t+2*s+1 := by
  simp only [D,F]
  constructor <;> ring

def pack (h a b c d : A) := a+b*h+c*h^2+d*h^3

theorem fold {h : A} (e : h^4=1-h^2) (a b c d u v w z : A) :
    let f := b*z+c*w+d*v
    let g := c*z+d*w
    let k := d*z
    pack h a b c d * pack h u v w z =
      pack h (a*u+f-k) (a*v+b*u+g) (a*w+b*v+c*u-f+2*k) (a*z+b*w+c*v+d*u-g) := by
  simp only [pack]
  linear_combination (b*z+c*w+d*v+(c*z+d*w)*h+d*z*(h^2-1))*e

theorem delay {h : A} (e : h^4=1-h^2) (a b c d u v w z : A) :
    pack h (a+u*h) (b+v*h) (c+w*h) (d+z*h) =
    pack h (a+z) (b+u) (c+v-z) (d+w) := by
  unfold pack
  linear_combination z*e

theorem detP (x l : A) (i : ℕ) :
    P x l (i+1)^2-x*P x l i*P x l (i+1)+l*P x l i^2=l^i := by
  induction i with
  | zero => simp [P]
  | succ i a =>
    rw [P,pow_succ]
    linear_combination l*a

theorem bitP (x l : A) (i : ℕ) :
    let a := P x l i
    let b := P x l (i+1)
    let z := a*b
    (P x l (2*i)=2*z-x*a^2 ∧ P x l (2*i+1)=x*z-2*l*a^2+l^i) ∧
    (P x l (2*i+1)=2*b^2-x*z-l^i ∧ P x l (2*i+2)=x*b^2-2*l*z) := by
  obtain ⟨a,b,c⟩ := twice x l i
  dsimp only
  rw [a,b,c]
  refine ⟨⟨by ring,?_⟩,⟨?_,by ring⟩⟩
  · linear_combination detP x l i
  · linear_combination -detP x l i

end LucasSpan

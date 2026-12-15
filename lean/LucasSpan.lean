import LucasRayBlock
import LucasRayUnit
import LucasRayRead
import LucasRayShape

/-! 相邻迹、伴随多项式与倍增。全部在交换环中进行。 -/
namespace LucasSpan
open BitRace.Hidden LucasBlend LucasRayJump
variable {A : Type} [CommRing A] {x u v : A}

def F (x : A) : ℕ → A
  | 0 => 0
  | 1 => 1
  | k+2 => x*F x (k+1)-F x k

theorem recur (t : A) (k : ℕ) : F t (k+2)=t*F t (k+1)-F t k := by rw [F]

theorem expr (x : A) (k : ℕ) : D x k=2*F x (k+1)-x*F x k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [D,F]
  | one => simp [D,F];ring
  | more k a b =>
    rw [D,a,b,recur x (k+1),recur x k]
    ring

theorem cassini (x : A) (k : ℕ) :
    F x (k+1)^2-x*F x (k+1)*F x k+F x k^2=1 := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    rw [recur x k]
    linear_combination ih

theorem disc (x : A) (k : ℕ) :
    D x k^2-(x^2-4)*F x k^2=4 := by
  rw [expr]
  linear_combination 4*cassini x k

theorem add (x : A) (i j : ℕ) :
    F x (i+j+1)=F x (i+1)*F x (j+1)-F x i*F x j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [F]
  | one => rw [recur x i];simp only [F];ring
  | more j a b =>
    rw [←Nat.add_assoc i j 1] at b
    rw [show i+(j+2)+1=i+j+1+2 by omega,recur x (i+j+1),
      b,a,recur x (j+1),recur x j]
    ring

theorem dup (x : A) (i : ℕ) :
    F x (2*i)=F x i*(2*F x (i+1)-x*F x i) := by
  cases i with
  | zero => simp [F]
  | succ i =>
    rw [show 2*(i+1)=i+(i+1)+1 by omega,add,recur x i]
    ring

theorem odd (x : A) (i : ℕ) : F x (2*i+1)=F x (i+1)^2-F x i^2 := by
  rw [two_mul,add];ring

theorem next (x : A) (i : ℕ) :
    F x (2*i+2)=F x (i+1)*(x*F x (i+1)-2*F x i) := by
  rw [←Nat.mul_succ,dup,recur x i]
  ring

theorem lucas (m : u*v=1) (k : ℕ) :
    u^k=F (u+v) (k+1)-v*F (u+v) k := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    rw [pow_succ,ih,recur (u+v) k]
    linear_combination -F (u+v) k*m

theorem multIndex (t : A) (i m : ℕ) :
    D t (m*i+1)=F (D t i) m*D t (i+1)+(F (D t i) (m+1)-D t i*F (D t i) m)*t := by
  induction m using Nat.twoStepInduction with
  | zero => simp [F,D]
  | one => simp [F]
  | more m a b =>
    have s := stride t (m*i+1) i
    rw [show m*i+1+2*i=(m+2)*i+1 by ring,show m*i+1+i=(m+1)*i+1 by ring,a,b] at s
    rw [recur (D t i) (m+1),recur (D t i) m]
    rw [recur (D t i) m] at s
    linear_combination s

theorem affine (t : A) (h : 13*t= -1) (i m : ℕ) :
    13*D t ((m+1)*i+1)=F (D t i) (m+1)*(13*D t (i+1))+F (D t i) m := by
  rw [multIndex,recur (D t i) m]
  linear_combination -F (D t i) m*h

theorem center (t : A) (h : 13*t= -1) (i m : ℕ) :
    26*D t (m*i+1)+D t (m*i)=F (D t i) m*(26*D t (i+1)+D t i) := by
  rw [multIndex,mul_comm m i,←compose,expr (D t i) m]
  linear_combination 2*(F (D t i) (m+1)-D t i*F (D t i) m)*h

theorem conic (t : A) (h : 13*t= -1) (i : ℕ) :
    169*D t i^2+D t i*(13*D t (i+1))+(13*D t (i+1))^2=675 := by
  induction i with
  | zero =>
    rw [D,D,h];ring
  | succ i ih =>
    rw [D]
    linear_combination ih+(13*t*D t (i+1)^2-26*D t i*D t (i+1))*h

theorem doubles (t : A) (h : 13*t= -1) (i : ℕ) :
    D t (2*i)=D t i^2-2 ∧
    13*D t (2*i+1)=D t i*(13*D t (i+1))+1 ∧
    13*D t (2*i+1)=(D t i+13*D t (i+1))^2+168*D t i^2-674 ∧
    D t (2*i)+13*D t (2*i+1)=(D t i+13*D t (i+1))^2+169*D t i^2-676 := by
  have a : D t (2*i)=D t i^2-2 := by
    rw [mul_comm,←compose];simp only [D];ring
  have b := affine t h i 1
  simp only [F] at b
  refine ⟨a,?_,?_,?_⟩
  · linear_combination b
  · linear_combination b-conic t h i
  · linear_combination a+b-conic t h i

theorem triples (t : A) (h : 13*t= -1) (i : ℕ) :
    D t (3*i)=D t i*(D t i^2-3) ∧
    13*D t (3*i+1)=13*D t (i+1)*(D t i^2-1)+D t i := by
  constructor
  · rw [mul_comm,←compose];simp only [D];ring
  have b := affine t h i 2
  simp only [F] at b
  linear_combination b

end LucasSpan

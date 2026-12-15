import LucasSpanOrbit

/-! 相邻下标的两路选择。每个分支的四个乘积共用右因子，不需要除法。 -/
namespace LucasWeave
open BitRace.Hidden LucasBlend LucasSpan
variable {A : Type} [CommRing A]

theorem evenD (x : A) (i : ℕ) : D x (2*i)=D x i*D x i-2 := by
  rw [mul_comm,←compose]
  simp only [D]

theorem cross (x : A) (i : ℕ) : D x (2*i+1)=D x i*D x (i+1)-x := by
  rw [expr x (2*i+1),LucasSpan.next,odd,expr x i,expr x (i+1),recur x i]
  linear_combination -x*cassini x i

theorem evenF (x : A) (i : ℕ) : F x (2*i)=F x i*D x i := by
  rw [dup,expr]

theorem leftF (x : A) (i : ℕ) : F x (2*i+1)=F x (i+1)*D x i-1 := by
  rw [odd,expr]
  linear_combination -cassini x i

theorem rightF (x : A) (i : ℕ) : F x (2*i+1)=F x i*D x (i+1)+1 := by
  rw [odd,expr,recur x i]
  linear_combination cassini x i

abbrev Pair (R : Type) := (R × R) × (R × R)

def atIndex (x b : A) (i : ℕ) : Pair A :=
  ((D x i, F x i*b), (D x (i+1), F x (i+1)*b))

def bit (x b : A) (s : Pair A) (c : Bool) : Pair A :=
  let ((u,v),(w,y)) := s
  if c then ((u*w-x,v*w+b),(w*w-2,y*w))
  else ((u*u-2,v*u),(w*u-x,y*u-b))

def appendBit (i : ℕ) (c : Bool) := 2*i+c.toNat

theorem step (x b : A) (i : ℕ) (c : Bool) :
    bit x b (atIndex x b i) c = atIndex x b (appendBit i c) := by
  cases c
  · simp only [bit,atIndex,appendBit,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,
      Nat.add_zero,evenD,evenF,cross,leftF,Prod.mk.injEq]
    refine ⟨⟨True.intro,?_⟩,⟨?_,?_⟩⟩ <;> ring
  · simp only [bit,atIndex,appendBit,↓reduceIte,Bool.toNat_true,
      show 2*i+1+1=2*(i+1) by omega,evenD,evenF,cross,rightF,Prod.mk.injEq]
    refine ⟨⟨True.intro,?_⟩,⟨True.intro,?_⟩⟩ <;> ring

theorem run (x b : A) (l : List Bool) (i : ℕ) :
    l.foldl (bit x b) (atIndex x b i) = atIndex x b (l.foldl appendBit i) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons,List.foldl_cons,step,ih]

def applyBlock (s : A × A) (m : ℕ) := (D s.1 m,F s.1 m*s.2)

theorem evaluate (x b : A) (l : List Bool) :
    (l.foldl (bit x b) ((2,0),(x,b))).1 = applyBlock (x,b) (l.foldl appendBit 0) := by
  rw [show ((2,0),(x,b)) = atIndex x b 0 by simp [atIndex,F,D], run]
  rfl

theorem join (s : A × A) (m n : ℕ) :
    applyBlock (applyBlock s m) n = applyBlock s (m*n) := by
  simp only [applyBlock,compose,LucasSpan.chain,mul_assoc]

theorem preserve (x b k : A) (e : b^2=k*(4-x^2)) (m : ℕ) :
    (F x m*b)^2=k*(4-D x m^2) := by
  rw [mul_pow,e]
  linear_combination k*disc x m

theorem bridge (t : A) (h : 13*t= -1) (i m : ℕ) :
    applyBlock (D t i,26*D t (i+1)+D t i) m =
      (D t (m*i),26*D t (m*i+1)+D t (m*i)) := by
  simp only [applyBlock,compose,center t h i m,mul_comm i m]

end LucasWeave

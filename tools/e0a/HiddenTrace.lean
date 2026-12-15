import HiddenWindows

/-! 无需除法的单迹恒等式，逐素因子使用。 -/
namespace BitRace.Hidden
variable {K : Type*} [CommRing K]

def W (y : K) : ℕ → K
  | 0 => 1
  | 1 => y-1
  | i+2 => y*W y (i+1)-W y i

def D (y : K) : ℕ → K
  | 0 => 2
  | 1 => y
  | i+2 => y*D y (i+1)-D y i

theorem atTwo (k : ℕ) : W (2:K) k = 1 := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rw [W]; ring
  | more k ih jh => rw [W,ih,jh]; ring

theorem atNegTwo (k : ℕ) : W (-2:K) k = (-1)^k*(2*k+1:ℕ) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [W]; push_cast; ring
  | one => rw [W]; push_cast; ring
  | more k ih jh => rw [W,ih,jh]; push_cast; rw [pow_succ,pow_succ]; ring

theorem traceD {x z : K} (unit : x*z=1) (k : ℕ) :
    D (x+z) k=x^k+z^k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [D]; ring
  | one => simp [D]
  | more k ih jh =>
    rw [D,ih,jh,pow_succ,pow_succ,pow_succ,pow_succ]
    linear_combination (x^k+z^k)*unit

theorem identity {z y : K} (rel : z*y=z^2+1) (k : ℕ) :
    z^k*(z+1)*W y k=z^(2*k+1)+1 := by
  induction k using Nat.twoStepInduction with
  | zero => rw [W]; ring
  | one => rw [W]; linear_combination (z+1)*rel
  | more k ih jh =>
    rw [W,show 2*(k+1+1)+1=2*k+1+4 by omega,pow_add z _ 4]
    rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_add z _ 2] at jh
    rw [pow_succ,pow_succ] at *
    linear_combination (z^2+1)*jh-z^2*ih+z^k*z*(z+1)*W y (k+1)*rel

theorem folded (a : K) (k : ℕ) :
    a*W (a^2-2) k=D a (2*k+1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [W,D]
  | one => norm_num [W,D]; ring
  | more k ih jh =>
    rw [W,mul_sub,mul_left_comm a,ih,jh]
    rw [show 2*(k+1+1)+1=2*k+1+2+2 by omega,show 2*(k+1)+1=2*k+1+2 by omega]
    generalize 2*k+1=m
    rw [D,D,D,D]
    ring

end BitRace.Hidden

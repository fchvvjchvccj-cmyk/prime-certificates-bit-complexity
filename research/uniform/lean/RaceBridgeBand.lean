import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! 负侧有符号终检。所有区间都清除分母，以免截断负数。 -/
namespace BitRace.Bridge

variable {A R T D Q U e z k M N : ℤ}

/-- D 是 A 的上取整立方根。这里直接给出可用整数比较核验的条件。 -/
structure Scale (A R T D : ℤ) : Prop where
  large : 262144 ≤ A
  rem : 0 ≤ R
  small : R < A
  pos : 0 < D
  lo : (D-1)^3 < A
  hi : A ≤ D^3
  budget : T^3 ≤ A^4

/-- 连分数近似只需交付这三条条件。允许余项为负数。 -/
structure Near (A R D Q U e : ℤ) : Prop where
  pos : 0 < Q
  cap : Q ≤ 2*D
  balance : Q*R = A*U+e
  error : (2*D+1)*|e| ≤ A

def spread (D : ℤ) : ℤ := 2*D*(D+1)

def Band (A T D Q M : ℤ) : Prop :=
  -(4*Q*D^2+4*A)-16*spread D ≤ 16*(A*M-Q*T) ∧
  16*(A*M-Q*T) ≤ (if Q*D^2 ≤ A then 4*A else A) + 16*spread D

theorem sizes (s : Scale A R T D) :
    64 ≤ D ∧ 8*D^3 ≤ 9*A ∧ 24*spread D < A := by
  have hd : 64 ≤ D := by
    by_contra! h
    have t := pow_le_pow_left₀ s.pos.le (show D ≤ 63 by omega) 3
    linarith only [s.hi, s.large, t]
  have t : 64*D^2 ≤ D^3 := by
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg D)]
  have v : 64*D ≤ D^2 := by
    linarith only [mul_le_mul_of_nonneg_right hd s.pos.le]
  unfold spread
  exact ⟨hd, by linarith only [s.lo,t,v,hd], by linarith only [s.lo,t,v,hd]⟩

theorem sizeBound (s : Scale A R T D) : T < (D+1)*(A-1) := by
  obtain ⟨hd,_,hw⟩ := sizes s
  unfold spread at hw
  have ha : 0 < A := by linarith only [s.large]
  have ht : T ≤ D*A := by
    by_contra! gt
    have h := pow_lt_pow_left₀ gt (mul_nonneg s.pos.le ha.le) (by decide : 3 ≠ (0:ℕ))
    rw [mul_pow] at h
    linarith only [h,s.budget,mul_le_mul_of_nonneg_right s.hi (pow_nonneg ha.le 3)]
  linarith only [ht,hw,hd,sq_nonneg D]

private theorem raised (s : Scale A R T D) (a : Near A R D Q U e)
    (big : A < Q*D^2) (u : 2*D*|e| ≤ A) :
    16*(-Q*z^2-e*z) ≤ A := by
  have ha : 0 < A := by linarith only [s.large]
  have h := pow_le_pow_left₀ (show 0 ≤ 2*D*|e| by have := s.pos; positivity) u 2
  rw [mul_pow,sq_abs] at h
  have he : 4*e^2 ≤ A*Q := by
    apply le_of_mul_le_mul_right _ (show 0 < D^2 by have := s.pos; positivity)
    linarith only [h,mul_lt_mul_of_pos_left big ha]
  apply le_of_mul_le_mul_left _ a.pos
  linarith only [he,sq_nonneg (2*Q*z+e)]

theorem capture (s : Scale A R T D) (a : Near A R D Q U e)
    (hz : 2*|z| ≤ D) (hk : |k| ≤ D+1)
    (eq : A*M-Q*T = -Q*z^2-e*z-Q*k) : Band A T D Q M := by
  have u : 2*D*|e| ≤ A := by linarith only [a.error,abs_nonneg e]
  have v : 4*|e*z| ≤ A := by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hz (abs_nonneg e),u]
  have lo := neg_le_abs (e*z)
  have hi := le_abs_self (e*z)
  have w : |Q*k| ≤ spread D := by
    rw [abs_mul, abs_of_pos a.pos]
    exact mul_le_mul a.cap hk (abs_nonneg k) (by linarith only [s.pos])
  have l := (abs_le.mp w).1
  have r := (abs_le.mp w).2
  have y := pow_le_pow_left₀ (show 0 ≤ 2*|z| by positivity) hz 2
  rw [mul_pow,sq_abs] at y
  have pay := mul_le_mul_of_nonneg_left y a.pos.le
  unfold Band
  constructor
  · linarith only [pay,eq,hi,v,r]
  split
  · linarith only [eq,lo,v,l,mul_nonneg a.pos.le (sq_nonneg z)]
  next big => linarith only [eq,l,raised (z:=z) s a (not_le.mp big) u]

private theorem orderBand (s : Scale A R T D) (a : Near A R D Q U e)
    (h : Band A T D Q M) (g : Band A T D Q N) : N ≤ M := by
  by_contra! gt
  have ha : 0 < A := by linarith only [s.large]
  have step := mul_le_mul_of_nonneg_left (show M+1 ≤ N by omega) ha.le
  obtain ⟨_,c,w⟩ := sizes s
  have u := g.2
  split at u
  next small => linarith only [step,h.1,u,small,w,ha]
  next => linarith only [step,h.1,u,w,c,ha,mul_le_mul_of_nonneg_right a.cap (sq_nonneg D)]

/-- 正根和负根只需共用一个候选 M。 -/
theorem unique (s : Scale A R T D) (a : Near A R D Q U e)
    (h : Band A T D Q M) (g : Band A T D Q N) : M = N :=
  le_antisymm (orderBand s a g h) (orderBand s a h g)

end BitRace.Bridge

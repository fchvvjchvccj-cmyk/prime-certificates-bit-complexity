import RacePrefixSign

/-! Mathlib 的雅可比定义使用素因子表。此处实际运行只做低位判断、
    减法、交换和除二。燃料是算术轮数，不能直接作为冻结机指令数。 -/

namespace BitRace.PlusTrace.Prefix

open EF.Criterion

def weight (a b : ℕ) := 2*(a.size+b.size)+a%2

def binary : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | i+1, a, b =>
    if b = 1 then 1 else
    if a = 0 then 0 else
    if a % 2 = 0 then
      let j := binary i (a/2) b
      if b%8 = 3 ∨ b%8 = 5 then -j else j
    else if b ≤ a then binary i (a-b) b
    else
      let j := binary i (b-a) a
      if a%4 = 3 ∧ b%4 = 3 then -j else j

variable {a b i : ℕ}

theorem shift (h : b ≤ a) :
    jacobiSym ((a-b : ℕ) : ℤ) b = jacobiSym a b := by
  apply jacobiSym.mod_left'
  rw [← Int.natCast_mod,← Int.natCast_mod,← Nat.mod_eq_sub_mod h]

theorem spec (hb : b%2 = 1) (hi : weight a b < i) :
    binary i a b = jacobiSym a b := by
  induction i generalizing a b with
  | zero => omega
  | succ i ih =>
    rw [binary]
    by_cases h₁ : b = 1
    · rw [ite_eq_left h₁,h₁,jacobiSym.one_right]
    rw [ite_eq_right h₁]
    by_cases h₀ : a = 0
    · rw [ite_eq_left h₀,h₀,Nat.cast_zero,jacobiSym.zero_left (by omega)]
    rw [ite_eq_right h₀]
    by_cases he : a%2 = 0
    · have ht : weight (a/2) b < i := by
        have := Binary.half_size (show 0 < a by omega)
        unfold weight at *
        omega
      rw [ite_eq_left he,ih hb ht]
      have hh : (a : ℤ)%2 = 0 := by omega
      simpa only [Int.natCast_div,Nat.cast_ofNat] using jacobiSym.even_odd hh hb
    rw [ite_eq_right he]
    by_cases h : b ≤ a
    · have ht : weight (a-b) b < i := by
        have := Nat.size_le_size (Nat.sub_le a b)
        unfold weight at *
        omega
      rw [ite_eq_left h,ih hb ht,shift h]
    have ht : weight (b-a) a < i := by
      have := Nat.size_le_size (Nat.sub_le b a)
      unfold weight at *
      omega
    have ha : a%2 = 1 := by omega
    rw [ite_eq_right h,ih ha ht,shift (by omega : a ≤ b)]
    exact jacobiSym.quadratic_reciprocity_if ha hb

/-- 一次询问的固定燃料上限。 -/
def symbol (n x : ℕ) := binary (4*n.size+2) x n

theorem correct (hb : b%2 = 1) (ha : a ≤ b) :
    symbol b a = jacobiSym a b := by
  apply spec hb
  have := Nat.size_le_size ha
  unfold weight
  omega

end BitRace.PlusTrace.Prefix

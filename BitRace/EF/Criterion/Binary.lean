import Mathlib

/-! 二进制链的整数规格和调用次数。不把一次模乘当成一条机器指令。 -/

namespace BitRace.EF.Criterion.Binary

variable {u q n b : ℕ}

/-- 从首个 1 初始化，返回模幂与执行的模乘个数。 -/
def compute (n a e : ℕ) : ℕ × ℕ :=
  if e < 2 then (a ^ e % n,0) else
  let t := compute n a (e/2)
  let y := t.1 * t.1 % n
  if e % 2 = 0 then (y,t.2 + 1) else (y * a % n,t.2 + 2)
termination_by e
decreasing_by omega

def calls (e : ℕ) := (compute 1 0 e).2

theorem half_size {e : ℕ} (he : 0 < e) : e.size = (e/2).size + 1 := by
  rw [← Nat.div2_val, ← Nat.size_eq_bits_len, ← Nat.size_eq_bits_len,
    Nat.div2_bits_eq_tail, List.length_tail, Nat.size_eq_bits_len]
  have := Nat.size_pos.mpr he
  omega

theorem spec (n a e : ℕ) :
    compute n a e = (a^e % n, calls e) ∧
    e.size - 1 ≤ calls e ∧ calls e ≤ 2 * (e.size - 1) := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases he : e < 2
    · have : e.size ≤ 1 := Nat.size_le.mpr he
      rw [compute, ite_eq_left he, calls, compute, ite_eq_left he]
      simp [Nat.sub_eq_zero_of_le this]
    obtain ⟨hr,hl,hu⟩ := ih (e/2) (by omega)
    have hh := half_size (show 0 < e by omega)
    have hp := Nat.size_pos.mpr (show 0 < e / 2 by omega)
    have hc : calls e = calls (e/2) + 1 + e % 2 := by
      unfold calls
      rw [compute, ite_eq_right he]
      split <;> simp only <;> omega
    rw [compute, ite_eq_right he, hr, hc]
    refine ⟨?_,by omega, by omega⟩
    simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_add]
    split
    next h =>
      rw [show e/2+e/2=e by omega]
      simp [h]
    next h =>
      rw [← pow_succ, show e/2+e/2+1=e by omega]
      simp [show e%2=1 by omega, Nat.add_assoc]

theorem value (n a e : ℕ) : (compute n a e).1 = a^e % n := by rw [(spec n a e).1]
theorem count (n a e : ℕ) : (compute n a e).2 = calls e := by rw [(spec n a e).1]

theorem size_mul (u q : ℕ) : (u*q).size ≤ u.size + q.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem pred_size (hn : 1 < n) : n.size ≤ (n-1).size+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.lt_size_self (n-1)
  omega

theorem chain (hn : 1 < n) (hu : n = q*u+1) :
    n.size ≤ calls u + calls q + 3 ∧ calls u + calls q ≤ 4 * n.size := by
  have h₀ := (spec 1 0 u).2
  have h₁ := (spec 1 0 q).2
  have hs := pred_size hn
  rw [hu, Nat.add_sub_cancel] at hs
  rw [hu]
  have hx := size_mul q u
  have hpu : 0 < u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hu; omega
  have hpq : 0 < q := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hu; omega
  have h₂ := Nat.size_le_size ((Nat.le_mul_of_pos_right q hpu).trans (Nat.le_succ _))
  have h₃ := Nat.size_le_size ((Nat.le_mul_of_pos_left u hpq).trans (Nat.le_succ _))
  change q.size ≤ (q*u+1).size at h₂
  change u.size ≤ (q*u+1).size at h₃
  omega

end BitRace.EF.Criterion.Binary

import BitRace.EF.Criterion.Search

/-!
格中保存的是泰勒系数乘格宽的相应幂，再乘一个统一正尺度。
父格到任一子格的转移只含固定整数线性组合，可以在一次逐位扫描中并行计算。
-/

namespace BitRace.EF.Criterion.Window

open Polynomial Finset

variable {P : ℤ[X]} {D : ℕ}

theorem shifted_coeff (hd : P.natDegree ≤ D) (a : ℤ) (j : ℕ) :
    (taylor a P).coeff j =
      ∑ m ∈ range (D + 1), P.coeff m * (a ^ (m - j) * m.choose j) := by
  conv_lhs => rw [P.as_sum_range' (D + 1) (by omega)]
  simp only [map_sum, finsetSum_coeff, taylor_monomial, coeff_C_mul, coeff_X_add_C_pow]

/-- 保存的尺度 c 为正，a 是左端点，d 是格的宽度。 -/
noncomputable def row (P : ℤ[X]) (c a d : ℕ) (j : ℕ) : ℤ :=
  c * (taylor (a : ℤ) P).coeff j * (d : ℤ) ^ j

/-- 运行中 v、B、D、j 都由有限控制给定。 -/
def matrix (D B v j m : ℕ) : ℤ :=
  (B : ℤ) ^ (D - m) * v ^ (m - j) * m.choose j

def linear (D B v j : ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ m ∈ range (D + 1), matrix D B v j m * a m

theorem row_base (P : ℤ[X]) (d j : ℕ) : row P 1 0 d j = P.coeff j * (d : ℤ) ^ j := by
  simp [row]

theorem zoom (hd : P.natDegree ≤ D) (B c a d v j : ℕ) :
    linear D B v j (row P c a (B * d)) = row P (B ^ D * c) (a + v * d) d j := by
  have hd' : (taylor (a : ℤ) P).natDegree ≤ D := (natDegree_taylor _ _).le.trans hd
  have ht : taylor ((a + v * d : ℕ) : ℤ) P =
      taylor ((v : ℤ) * d) (taylor (a : ℤ) P) := by
    rw [taylor_taylor, Nat.cast_add, Nat.cast_mul, add_comm]
  unfold linear row
  rw [ht, shifted_coeff hd', mul_sum, sum_mul]
  apply sum_congr rfl
  intro m hm
  have hm' : m ≤ D := Nat.le_of_lt_succ (mem_range.mp hm)
  unfold matrix
  by_cases hj : j ≤ m
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_pow]
    have h₁ : (B : ℤ) ^ (D - m) * B ^ m = (B : ℤ) ^ D := by
      rw [← pow_add, Nat.sub_add_cancel hm']
    have h₂ : (d : ℤ) ^ (m - j) * d ^ j = (d : ℤ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [← h₁, ← h₂]
    ring
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]

/-- 常数项的符号即为该端点的符号，包括精确的零。 -/
theorem endpoint (hd : P.natDegree ≤ D) (B c a d v : ℕ) :
    linear D B v 0 (row P c a (B * d)) = ((B : ℤ) ^ D * c) * value P (a + v * d) := by
  rw [zoom hd]
  simp [row, taylor_coeff_zero, value]

theorem endpoint_sign (hd : P.natDegree ≤ D) {B c : ℕ} (hb : 0 < B) (hc : 0 < c)
    (a d v : ℕ) :
    Int.sign (linear D B v 0 (row P c a (B * d))) = Int.sign (value P (a + v * d)) := by
  rw [endpoint hd, Int.sign_mul, Int.sign_eq_one_of_pos (by positivity), one_mul]

end BitRace.EF.Criterion.Window

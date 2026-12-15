import CubicUnion

/-! 连续参数的分组费用。把每组的命中上界与总风险分开。 -/
namespace BitRace.Triad

theorem blockExponent {h : ℕ} (large : 48 ≤ h) :
    (4:ℚ)^24 * 2^(37*h) < (3^h)^24 := by
  have c : (4:ℚ)^24 ≤ 2^h := by
    rw [show (4:ℚ)=2^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) large
  calc
    _ ≤ 2^h*2^(37*h) := mul_le_mul_of_nonneg_right c (by positivity)
    _ = ((2:ℚ)^38)^h := by rw [← pow_add,← pow_mul,show h+37*h=38*h by omega]
    _ < ((3:ℚ)^24)^h := by
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    _ = _ := by rw [← pow_mul,← pow_mul,mul_comm 24]

theorem blockRisk {b h m : ℕ} {D : ℚ} (sq : D^2 ≤ 2^b) (large : 48 ≤ h)
    (budget : 12*(b+12) ≤ 37*h*m) :
    D*(4/3^h:ℚ)^m < 1/64 := by
  have mp : m ≠ 0 := by intro e; simp [e] at budget
  have one : (4/3^h:ℚ)^24 * 2^(37*h) < 1 := by
    rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact blockExponent large
  have a : ((4/3^h:ℚ)^m)^24 * 2^(37*h*m) < 1 := by
    have z := pow_lt_one₀ (by positivity) one mp
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm 24] at z
    rwa [← pow_mul]
  have t : D^24 * 64^24 ≤ 2^(37*h*m) := by
    calc
      _ = (D^2)^12*2^144 := by rw [← pow_mul]; norm_num
      _ ≤ ((2:ℚ)^b)^12*2^144 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) sq _) (by positivity)
      _ = (2:ℚ)^(12*(b+12)) := by rw [← pow_mul,← pow_add,show b*12+144=12*(b+12) by omega]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) budget
  have bound := lt_of_le_of_lt (mul_le_mul_of_nonneg_left t
    (by positivity : 0 ≤ ((4/3^h:ℚ)^m)^24)) a
  by_contra! bad
  have g : (1:ℚ) ≤ (D*(4/3^h:ℚ)^m*64)^24 := one_le_pow₀ (by linarith)
  rw [mul_pow,mul_pow] at g
  exact (not_le_of_gt bound) (by convert g using 1; ring)

theorem fitsTestCount {b h m w : ℕ}
    (low : 111*(w+h+5) ≤ b) (tail : b/3 ≤ w+h*m+h) :
    12*(b+12) ≤ 37*h*m := by
  rw [mul_assoc 37]
  omega

end BitRace.Triad

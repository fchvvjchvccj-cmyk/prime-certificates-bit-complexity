import BitRace.RelationRace

namespace BitRace.Relations.Volume

variable {n r m : ℕ}

theorem length (hb : 2048 ≤ n.size) (size : n < (r+1)^2)
    (bound : (r:ℝ)^2 ≤ (14/5:ℝ)^m) :
    35*n.size < 52*m+105 := by
  have h : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
  have pos : 0 < r := by
    by_contra! zero
    have : n.size ≤ 1 := Nat.size_le.mpr (by
      rw [Nat.eq_zero_of_le_zero zero] at size
      omega)
    omega
  have nr : 2^(n.size-1) < 4*r^2 := by
    have u := Nat.pow_le_pow_left (by omega : r+1 ≤ 2*r) 2
    rw [mul_pow] at u
    exact (h.trans_lt size).trans_le u
  have rv : (2:ℝ)^(n.size-1) < 4*(r:ℝ)^2 := by exact_mod_cast nr
  have ht : (14/5:ℝ)^35 ≤ 2^52 := by norm_num
  have fin : (2:ℝ)^((n.size-1)*35) < 2^(70+52*m) := by
    calc
      _ < (4*(14/5:ℝ)^m)^35 := by
        rw [pow_mul]
        exact pow_lt_pow_left₀ (rv.trans_le (mul_le_mul_of_nonneg_left bound (by norm_num)))
          (by positivity) (by decide)
      _ = 2^70*((14/5:ℝ)^35)^m := by
        rw [mul_pow,← pow_mul,mul_comm m, pow_mul]
        norm_num
      _ ≤ 2^(70+52*m) := by
        rw [pow_add,pow_mul]
        gcongr
  have e := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp fin
  omega

theorem exceeds {b : ℕ} (hb : 2048 ≤ b) (le : 35*b < 52*m+105) :
    CM.U b+2*b < m*b := by
  have h : 2*b+30 < 3*m := by omega
  have up := CM.U_upper b
  have row := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < b)
  nlinarith only [up,row]

end BitRace.Relations.Volume

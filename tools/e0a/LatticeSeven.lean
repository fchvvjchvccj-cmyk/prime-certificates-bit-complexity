import CubicWide

/-! 七维对称窗口与精确整数常数。 -/
namespace BitRace.LatticeEnd

theorem window {n b h J x y : ℕ} (small : n < 2^b) (prod : n=x*y)
    (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) (cover : b ≤ J*h) :
    ∃ j < J, j*h < b ∧ 2^(j*h) ≤ x ∧ x < 2^((j+1)*h) ∧
      y ≤ 2^(b-j*h) ∧ 2^((j+1)*h)*2^(b-j*h) = 2^(b+h) := by
  have xb : x < 2^b := lt_of_le_of_lt (by rw [prod]; exact Nat.le_mul_of_pos_right _ hy) small
  have l : x.log2 < b := (Nat.log2_lt hx.ne').mpr xb
  let j := x.log2/h
  have lo : j*h ≤ x.log2 := Nat.div_mul_le_self _ _
  have lt := lt_of_le_of_lt lo l
  have jl : j < J := (Nat.div_lt_iff_lt_mul hh).mpr (l.trans_le cover)
  have low : 2^(j*h) ≤ x := (Nat.le_log2 hx.ne').mp lo
  have high : x < 2^((j+1)*h) := (Nat.log2_lt hx.ne').mp (by
    rw [add_mul,one_mul]
    have u := Nat.mod_add_div x.log2 h
    have v := Nat.mod_lt x.log2 hh
    unfold j
    rw [mul_comm (x.log2/h)]
    omega)
  refine ⟨j,jl,lt,low,high,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(j*h) by positivity)
    rw [← pow_add,Nat.add_sub_of_le lt.le]
    exact (Nat.mul_le_mul_right _ low).trans (prod ▸ small.le)
  · rw [← pow_add,add_mul,one_mul,show j*h+h+(b-j*h)=b+h by omega]

theorem seven {F b n h : ℕ} (large : 290 ≤ b) (lower : 2^(b-1) ≤ n)
    (step : 32*h ≤ b+31) (power : n^3 ≤ F^10) :
    7^7*2^21*(2^(b+h))^12 < F^42 := by
  have l : 7^7*2^21*(2^(b+h))^12 < 2^(41+(b+h)*12) := by
    rw [pow_add 2 41,pow_mul]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have u : (2^(41+(b+h)*12))^5 ≤ (F^42) ^ 5 := by
    calc
      _ = 2^((41+(b+h)*12)*5) := by rw [pow_mul]
      _ ≤ 2^((b-1)*63) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^(b-1))^63 := by rw [pow_mul]
      _ ≤ n^63 := Nat.pow_le_pow_left lower _
      _ = (n^3)^21 := by rw [← pow_mul]
      _ ≤ (F^10)^21 := Nat.pow_le_pow_left power _
      _ = (F^42)^5 := by rw [← pow_mul,← pow_mul]
  exact l.trans_le (le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity) u)

theorem fromNorm {D s F U V c : ℕ} (pos : 0 < F)
    (lll : c^D ≤ D^D * 2^(s*D) * (F^(s*D))^2 * (U*V)^(s*(s+1)))
    (room : D^D*2^(s*D)*(U*V)^(s*(s+1)) < F^(2*s*D)) :
    c < (F^(2*s))^2 := by
  by_contra! bad
  have u := (Nat.pow_le_pow_left bad D).trans lll
  have v := Nat.mul_lt_mul_of_pos_right room (show 0 < (F^(s*D))^2 by positivity)
  apply (not_lt_of_ge u)
  rw [mul_right_comm _ ((F^(s*D))^2)]
  apply lt_of_lt_of_eq v
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  congr 1
  ring

end BitRace.LatticeEnd

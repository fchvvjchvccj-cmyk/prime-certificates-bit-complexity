import BitRace.EF.Criterion.MulDigit

/-! 交错模乘的整数层。每次只查一个固定宽度的负逆元表。取额外两位，
    保证输入、输出均能使用小于 2n 的冗余代表，无需每轮条件减法。 -/

namespace BitRace.EF.Criterion.Mont

open MulDigit

variable {K n x y i N t : ℕ}

def low (K n z : ℕ) : Digit K :=
  ⟨(-(z : ZMod (2^K)) * (n : ZMod (2^K))⁻¹).val, ZMod.val_lt _⟩

theorem low_mod (K n z : ℕ) : low K (n % 2^K) (z % 2^K) = low K n z := by
  simp [low, ZMod.natCast_mod]

theorem cancel (ho : Odd n) (K z : ℕ) : 2^K ∣ z + (low K n z).val * n := by
  have hc : n.Coprime (2^K) := (Nat.coprime_two_right.mpr ho).pow_right _
  have h : (n : ZMod (2^K)) * (n : ZMod (2^K))⁻¹ = 1 := by
    rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast,
      ← Nat.gcd_rec, hc.symm.gcd_eq_one, Nat.cast_one]
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_mul, low, ZMod.natCast_zmod_val]
  rw [mul_assoc, mul_comm _ (n : ZMod (2^K)), h]
  simp

def raw (K n x y t : ℕ) :=
  let z := t + x % 2^K * y
  z + (low K n z).val * n

def running (K n x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => raw K n (x / (2^K)^j) y (running K n x y j) / 2^K

theorem expansion (ho : Odd n) (K x y i : ℕ) :
    ∃ d < (2^K)^i, (2^K)^i * running K n x y i = (x % (2^K)^i) * y + d*n := by
  induction i with
  | zero => exact ⟨0, by simp, by simp [running,Nat.mod_one]⟩
  | succ i ih =>
    obtain ⟨d,hd,he⟩ := ih
    let B := 2^K
    let t := running K n x y i
    let z := t + x / B^i % B * y
    let g := low K n z
    have hh : d + B^i * g.val < B^i * B := by
      have hs : B^i * (g.val + 1) ≤ B^i * B := Nat.mul_le_mul_left _ g.isLt
      rw [Nat.mul_add, Nat.mul_one] at hs
      change d < B^i at hd
      omega
    refine ⟨d+B^i*g.val,by rw [pow_succ]; exact hh,?_⟩
    have hc : B * ((z + g.val*n) / B) = z + g.val*n :=
      Nat.mul_div_cancel' (cancel ho K z)
    change B^(i+1) * ((z + g.val*n)/B) = (x % B^(i+1)) * y + (d+B^i*g.val)*n
    rw [pow_succ, mul_assoc, hc, Nat.mod_mul]
    change B^i * t = (x%B^i)*y+d*n at he
    unfold z
    linarith only [he]

theorem raw_lt (K n x y t : ℕ) (ht : t < y+n) :
    raw K n x y t < 2^K * (y+n) := by
  have hx := Nat.mul_le_mul_right y (show x%2^K+1 ≤ 2^K from Nat.mod_lt _ (by positivity))
  have hd := Nat.mul_le_mul_right n (show (low K n (t+x%2^K*y)).val + 1 ≤ 2^K from
    (low K n (t+x%2^K*y)).isLt)
  unfold raw
  dsimp only
  linarith only [ht,hx,hd]

theorem running_lt (hn : 0 < n) (K x y i : ℕ) :
    running K n x y i < y+n := by
  induction i with
  | zero => simp only [running]; omega
  | succ i ih =>
    rw [running, Nat.div_lt_iff_lt_mul (by positivity), mul_comm (y+n)]
    exact raw_lt _ _ _ _ _ ih

theorem redc (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n) (hy : y < 2*n) :
    running K n x y N < 2*n ∧ (2^K)^N * running K n x y N ≡ x*y [MOD n] := by
  obtain ⟨d,hd,he⟩ := expansion ho K x y N
  rw [Nat.mod_eq_of_lt (by omega : x < (2^K)^N)] at he
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := (2^K)^N)
    rw [he]
    have ha := Nat.mul_lt_mul_of_lt_of_lt hx hy
    nlinarith only [ha,Nat.mul_le_mul_right n hd.le,Nat.mul_le_mul_left n hR]
  · rw [he]
    simp [Nat.ModEq]

end BitRace.EF.Criterion.Mont

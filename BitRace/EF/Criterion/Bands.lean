import BitRace.EF.Criterion.Window

/-! 固定 k 后，只需 k−2 段，每段的次数小于 4k。用整数指数做全部体积比较。 -/

namespace BitRace.EF.Criterion.Window

open Finset Polynomial

variable {n k z i F d x u : ℕ}

/-- 每一段以 R = 2^z 为基。第 i 段覆盖 R^i ≤ x < R^(i+1)。 -/
def depth (k i : ℕ) := k + 2 + i

def bits (k z i j : ℕ) := z * (depth k i ^ 2 - 1 - (i + 1) * j)

abbrev BandBox (k z i : ℕ) := Box (fun j : Fin (4 * k) => bits k z i j.val)

/-- 位数不会被自然数的减法截到零。 -/
private theorem room (hk : 2 ≤ k) {j : ℕ} (hj : j < 4 * k) :
    (i + 1) * j + 1 ≤ depth k i ^ 2 := by
  have h := Nat.mul_le_mul_left (i + 1) hj.le
  unfold depth
  nlinarith only [two_mul_le_add_sq k (i + 2), h, hk]

private theorem triangle (t : ℕ) :
    2 * (∑ j : Fin t, (t - j.val)) = t * (t + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => t - j)]
  have h (j : ℕ) (hj : j ∈ range t) : (t - j) + (t - (t - 1 - j)) = t + 1 := by
    have := mem_range.mp hj
    omega
  have he := sum_const_nat (s := range t) h
  rw [sum_add_distrib, sum_range_reflect (fun j => t - j), card_range, ← two_mul] at he
  exact he

private theorem bit_sum (hk : 2 ≤ k) (z i : ℕ) :
    2 * (∑ j : Fin (4 * k), bits k z i j.val) +
      4 * k * z * ((i + 1) * (4 * k - 1) + 2) = 4 * k * z * (2 * depth k i ^ 2) := by
  rw [Fin.sum_univ_eq_sum_range (bits k z i)]
  have h (j : ℕ) (hj : j ∈ range (4 * k)) :
      bits k z i j + bits k z i (4 * k - 1 - j) +
        z * ((i + 1) * (4 * k - 1) + 2) = z * (2 * depth k i ^ 2) := by
    have h₁ := mem_range.mp hj
    have h₂ := room (i := i) hk h₁
    have h₃ := room (i := i) hk (by omega : 4 * k - 1 - j < 4 * k)
    have h₄ := congrArg ((i + 1) * ·) (show j + (4 * k - 1 - j) = 4 * k - 1 by omega)
    rw [mul_add] at h₄
    unfold bits
    rw [← mul_add, ← mul_add]
    congr 1
    omega
  have he := sum_const_nat (s := range (4 * k)) h
  rw [sum_add_distrib, sum_add_distrib, sum_range_reflect, sum_const, card_range, smul_eq_mul,
    ← two_mul] at he
  rw [mul_assoc (4 * k) z, mul_assoc (4 * k) z]
  exact he

/-- 抽屉数严格少于候选向量数。余量来自 (t−2k)^2 + 3k−3。 -/
theorem volume (hk : 2 ≤ k) (hz : 0 < z) (hn : n < (2 ^ z) ^ (4 * k)) (i : ℕ) :
    n ^ (∑ j : Fin (depth k i), (depth k i - j.val)) <
      2 ^ (∑ j : Fin (4 * k), bits k z i j.val) := by
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hn.le _)
  rw [← pow_mul, ← pow_mul, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]
  have hm : depth k i * (depth k i + 1) + ((i + 1) * (4 * k - 1) + 2) <
      2 * depth k i ^ 2 := by
    have hh := congrArg ((i + 1) * ·) (show 4 * k - 1 + 1 = 4 * k by omega)
    rw [mul_add] at hh
    unfold depth
    nlinarith only [hk, hh, two_mul_le_add_sq k (i + 2)]
  have hv := Nat.mul_lt_mul_of_pos_left hm (show 0 < 4 * k * z by positivity)
  rw [mul_add, ← bit_sum hk z i, ← triangle] at hv
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  linarith only [hv]

/-- 每段都能用两组不同的短自然数系数表示非零消去多项式。 -/
theorem exists_band (hk : 2 ≤ k) (hz : 0 < z) (hn : n < (2 ^ z) ^ (4 * k))
    (hn₀ : 0 < n) (u i : ℕ) :
    ∃ a b : BandBox k z i, a ≠ b ∧ Aligned n u (depth k i) (form a - form b) :=
  box_collision hn₀ _ _ (volume hk hz hn i)

/-- 将盒子的严格上界转换成对应除数的 t 次幂。 -/
theorem band_height (hk : 2 ≤ k) (hz : 4 * k < 2 ^ z)
    (hf : (2 ^ z) ^ (k + 2) ≤ F)
    (hl : (2 ^ z) ^ i ≤ x) (hu : x < (2 ^ z) ^ (i + 1))
    (hd : F * x < d) (a : BandBox k z i) :
    (∑ j : Fin (4 * k), (a j).val * x ^ j.val) < d ^ depth k i := by
  let R := 2 ^ z
  let t := depth k i
  have h (j : Fin (4 * k)) : (a j).val * x ^ j.val ≤ R ^ (t ^ 2 - 1) := by
    have ha : (a j).val < R ^ (t ^ 2 - 1 - (i + 1) * j.val) := by
      unfold R
      rw [← pow_mul]
      exact (a j).isLt
    have h₁ := room (i := i) hk j.isLt
    have hm := Nat.mul_le_mul ha.le (Nat.pow_le_pow_left hu.le j.val)
    change _ ≤ _ * (R ^ (i + 1)) ^ j.val at hm
    rw [← pow_mul R (i + 1) j.val, ← pow_add, Nat.sub_add_cancel (by unfold t; omega)] at hm
    exact hm
  have ht : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ (by unfold t depth; omega)
  have hd' : R ^ t < d := by
    unfold t depth
    rw [pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul hf hl) hd
  refine lt_of_le_of_lt (sum_le_card_nsmul univ _ _ fun j _ => h j) ?_
  rw [card_univ, Fintype.card_fin, smul_eq_mul]
  calc
    _ < R * R ^ (t ^ 2 - 1) := Nat.mul_lt_mul_of_pos_right hz (by unfold R; positivity)
    _ = (R ^ t) ^ t := by
      rw [← pow_succ' R (t ^ 2 - 1), ← pow_mul R t t]
      exact congrArg (fun j => R ^ j) (by rw [← sq t]; omega)
    _ ≤ _ := Nat.pow_le_pow_left hd'.le _

theorem band_root {a b : BandBox k z i} (hk : 2 ≤ k) (hz : 4 * k < 2 ^ z)
    (hf : (2 ^ z) ^ (k + 2) ≤ F) (hn : n = F * u + 1) (he : d = F * x + 1)
    (ha : Aligned n u (depth k i) (form a - form b)) (hd : d ∣ n)
    (hl : (2 ^ z) ^ i ≤ x) (hu : x < (2 ^ z) ^ (i + 1)) :
    (form a - form b).eval (x : ℤ) = 0 :=
  root_of_bounds ha hd (quotient_center hn he hd) (band_height hk hz hf hl hu (by omega))

/-- 只需覆盖到平方根。相邻段左闭右开，边界点不会丢失。 -/
theorem locate (hk : 2 ≤ k) (hz : 4 * k < 2 ^ z) (hn : n < (2 ^ z) ^ (4 * k))
    (hf : (2 ^ z) ^ (k + 2) ≤ F) (hx : 0 < x) (he : d = F * x + 1) (hd : d ^ 2 ≤ n) :
    ∃ i < k - 2, (2 ^ z) ^ i ≤ x ∧ x < (2 ^ z) ^ (i + 1) := by
  let R := 2 ^ z
  have hl : 1 < R := by unfold R; omega
  have hu : x < R ^ (k - 2) := by
    by_contra! h
    have hm := Nat.mul_le_mul hf h
    change R ^ (k + 2) * R ^ (k - 2) ≤ F * x at hm
    rw [← pow_add, show k + 2 + (k - 2) = 2 * k by omega] at hm
    have h₁ := Nat.pow_le_pow_left (show R ^ (2 * k) ≤ d by omega) 2
    rw [← pow_mul, show 2 * k * 2 = 4 * k by ring] at h₁
    exact hn.not_ge (h₁.trans hd)
  exact ⟨Nat.log R x, Nat.log_lt_of_lt_pow hx.ne' hu,
    Nat.pow_log_le_self _ hx.ne', Nat.lt_pow_succ_log_self hl _⟩

end BitRace.EF.Criterion.Window

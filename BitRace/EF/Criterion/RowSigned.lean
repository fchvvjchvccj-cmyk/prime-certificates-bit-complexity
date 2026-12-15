import BitRace.EF.Criterion.RowPrefix

/-! 允许把一个系数换成它的负数，免收符号、边界和前导零。
    整行还可共用任意非零比例。 -/

namespace BitRace.EF.Criterion.Single.Storage

open Finset

variable {p t i : ℕ} [Fact p.Prime] {c : ZMod p}

def magnitude (v : ZMod p) : ℕ := min v.val (-v).val
noncomputable def weight (c : ZMod p) (t i : ℕ) := (magnitude (entry 1 c t i)).size

theorem minimal {v : ZMod p} {s : ℕ} (h : (s : ZMod p) = v ∨ (s : ZMod p) = -v) :
    magnitude v ≤ s := by
  rcases h with h|h
  · exact (min_le_left _ _).trans (by rw [← h,ZMod.val_natCast]; exact Nat.mod_le _ _)
  · exact (min_le_right _ _).trans (by rw [← h,ZMod.val_natCast]; exact Nat.mod_le _ _)

theorem mag_sq (v : ZMod p) : (magnitude v : ZMod p)^2 = v^2 := by
  unfold magnitude
  rcases min_choice v.val (-v).val with e|e <;> simp [e]

theorem positive (hc : c ≠ 0) (ht : t < p) (hi : i ≤ t) :
    0 < magnitude (entry 1 c t i) := by
  have h := entry_ne one_ne_zero hc ht hi
  exact lt_min (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr h))
    (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (neg_ne_zero.mpr h)))

theorem symmetric (c : ZMod p) (hi : i ≤ t) : weight c t (t-i) = weight c t i := by
  simp only [weight,entry,Polynomial.coeff_X_add_C_pow,one_pow,Nat.choose_symm hi]

theorem small_eq {x y : ℕ} (h : (x : ZMod p)^2 = (y : ZMod p)^2) (hs : x+y < p) :
    x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (by omega) (by omega)
  · have hv : p ∣ x+y := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_add,h,neg_add_cancel])
    have he : ¬ 0 < x+y := fun h => hs.not_ge (Nat.le_of_dvd h hv)
    omega

set_option exponentiation.threshold 2000 in
theorem grow (c : ZMod p) (hi : 4*(i+1) ≤ t)
    (h₁ : weight c t i ≤ 1850) (h₂ : weight c t (i+1) ≤ 1850)
    (ht : 2*t*2^1850 ≤ p) :
    3*magnitude (entry 1 c t i) ≤ magnitude (entry 1 c t (i+1)) := by
  let a := magnitude (entry 1 c t i)
  let b := magnitude (entry 1 c t (i+1))
  have he : b*(i+1) = a*(t-i) := by
    apply small_eq (p := p)
    · unfold a b
      rw [Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow,mag_sq,mag_sq,← mul_pow,← mul_pow]
      have h := relation 1 c (by omega : i < t)
      rw [mul_one] at h
      rw [h]
    · have h₃ : b < 2^1850 := Nat.size_le.mp h₂
      have h₄ : a < 2^1850 := Nat.size_le.mp h₁
      have h₅ := Nat.mul_lt_mul_of_pos_right h₃ (show 0 < i+1 by omega)
      have h₆ := Nat.mul_lt_mul_of_pos_right h₄ (show 0 < t-i by omega)
      apply lt_of_lt_of_le _ ht
      nlinarith only [h₅,h₆,Nat.mul_le_mul_left (2^1850) (show i+1 ≤ t by omega),
        Nat.mul_le_mul_left (2^1850) (Nat.sub_le t i)]
  change 3*a ≤ b
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < i+1)
  rw [he]
  nlinarith only [Nat.mul_le_mul_left a (show 3*(i+1) ≤ t-i by omega)]

end BitRace.EF.Criterion.Single.Storage

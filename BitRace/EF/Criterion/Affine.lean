import Mathlib

/-! 公平币提供两个 W+s 位字。在模 2^(W+s) 上逐次加步长并舍去低 s 位。
    前 2^s 项两两独立且各自均匀。证明中的环逆元只用来计数，执行不求逆元。 -/

namespace BitRace.EF.Criterion.Affine

open Finset

variable {L N : ℕ} [NeZero L] [NeZero N]

abbrev Word (L N : ℕ) := ZMod (L * N)
abbrev Seed (L N : ℕ) := Word L N × Word L N

def high (L N : ℕ) (x : Word L N) : ZMod N := ↑(x.val / L)

def draw (L N : ℕ) (i : ℕ) (o : Seed L N) : ZMod N :=
  high L N (o.1 + i * o.2)

theorem high_shift (x : Word L N) (a : ZMod N) :
    high L N (x + ↑(L * a.val)) = high L N x + a := by
  have hL := NeZero.pos L
  have he : x + (↑(L * a.val) : Word L N) = ↑(x.val + L * a.val) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [he, high, high, ZMod.val_natCast, Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ hL, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]

/-- 非零下标差可能不可逆，但其与模数的最大公约数总能整除被舍去的块长。 -/
theorem guard_dvd {w s d : ℕ} (hd : 0 < d) (h : d ≤ 2 ^ s) :
    Nat.gcd d (2 ^ s * 2 ^ w) ∣ 2 ^ s := by
  rw [← pow_add]
  obtain ⟨i, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right d (2 ^ (s + w)))
  have hle := (Nat.le_of_dvd hd (Nat.gcd_dvd_left d (2 ^ (s + w)))).trans h
  rw [he] at hle ⊢
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle)

omit [NeZero L] [NeZero N] in
private theorem can_shift {d : ℕ} (h : Nat.gcd d (L * N) ∣ L)
    (hd : d < L * N) (a : ZMod N) :
    ∃ z : Word L N, (d : Word L N) * z = ↑(L * a.val) := by
  obtain ⟨c, hc⟩ := dvd_trans h (dvd_mul_right L a.val)
  refine ⟨(d : Word L N)⁻¹ * ↑c, ?_⟩
  rw [← mul_assoc, ZMod.mul_inv_eq_gcd, ZMod.val_natCast_of_lt hd, hc, Nat.cast_mul]

/-- 零和函数在任意平移后的步进序列上的总和为零。 -/
theorem centered_step {d : ℕ} (h : Nat.gcd d (L * N) ∣ L) (hd : d < L * N)
    (f : ZMod N → ℚ) (hf : ∑ a, f a = 0) (x : Word L N) :
    ∑ y : Word L N, f (high L N (x + d * y)) = 0 := by
  let g (y : Word L N) := high L N (x + d * y)
  have he (a : ZMod N) : (∑ y, f (g y + a)) = ∑ y, f (g y) := by
    obtain ⟨z, hz⟩ := can_shift h hd a
    rw [← Equiv.sum_comp (Equiv.addRight z) (fun y => f (g y))]
    apply sum_congr rfl
    intro y _
    change f (high L N (x + d * y) + a) = f (high L N (x + d * (y + z)))
    rw [mul_add, hz, ← add_assoc, high_shift]
  have he' : ∑ a : ZMod N, ∑ y, f (g y + a) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun y _ => (Equiv.sum_comp (Equiv.addLeft (g y)) f).trans hf
  simp only [he, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at he'
  exact (mul_eq_zero.mp he').resolve_left (by exact_mod_cast NeZero.ne N)

/-- 一个下标的边缘和。 -/
theorem marginal (L : ℕ) [NeZero L] (i : ℕ) (f : ZMod N → ℚ) :
    (∑ o : Seed L N, f (draw L N i o)) = (L * N : ℕ) * (L : ℚ) * ∑ a, f a := by
  let g := fun x : Word L N => f (high L N x)
  have hh (a : ZMod N) : (∑ x : Word L N, f (high L N x + a)) = ∑ x, g x := by
    rw [← Equiv.sum_comp (Equiv.addRight (↑(L * a.val) : Word L N)) g]
    apply sum_congr rfl
    intro x _
    exact congrArg f (high_shift x a).symm
  have hg : (∑ x, g x) = (L : ℚ) * ∑ a, f a := by
    have h₁ : (∑ a : ZMod N, ∑ x : Word L N, f (high L N x + a)) =
        ∑ _x : Word L N, ∑ a, f a := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.addLeft (high L N x)) f
    simp only [hh, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul] at h₁
    apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne N : (N : ℚ) ≠ 0)
    linarith only [h₁]
  rw [Fintype.sum_prod_type, sum_comm]
  calc
    _ = ∑ _y : Word L N, ∑ x, g x := by
      exact sum_congr rfl fun y _ => Equiv.sum_comp (Equiv.addRight ((i : Word L N) * y)) g
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, hg, mul_assoc]

private theorem mixed_lt {i j : ℕ} (h : ∀ d : ℕ, 0 < d → d < L → Nat.gcd d (L * N) ∣ L)
    (hij : i < j) (hj : j < L) (f : ZMod N → ℚ) (hf : ∑ a, f a = 0) :
    ∑ o : Seed L N, f (draw L N i o) * f (draw L N j o) = 0 := by
  have hd : j - i < L * N :=
    (show j - i < L by omega).trans_le (Nat.le_mul_of_pos_right _ (NeZero.pos _))
  have hj' : (j : Word L N) = ↑(j - i) + (i : Word L N) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hij.le]
  rw [Fintype.sum_prod_type, sum_comm]
  let g (x y : Word L N) := f (high L N x) * f (high L N (x + ↑(j - i) * y))
  calc
    _ = ∑ y, ∑ x, g x y := by
      apply sum_congr rfl
      intro y _
      rw [← Equiv.sum_comp (Equiv.addRight ((i : Word L N) * y)) (fun x => g x y)]
      apply sum_congr rfl
      intro x _
      change f (high L N (x + (i : Word L N) * y)) * f (high L N (x + (j : Word L N) * y)) =
        g (x + (i : Word L N) * y) y
      rw [hj', add_mul, add_comm (↑(j - i) * y) _, ← add_assoc]
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro x _
      unfold g
      rw [← mul_sum, centered_step (h (j - i) (by omega) (by omega)) hd f hf, mul_zero]

theorem mixed {i j : ℕ} (h : ∀ d : ℕ, 0 < d → d < L → Nat.gcd d (L * N) ∣ L)
    (hi : i < L) (hj : j < L) (hne : i ≠ j) (f : ZMod N → ℚ) (hf : ∑ a, f a = 0) :
    ∑ o : Seed L N, f (draw L N i o) * f (draw L N j o) = 0 := by
  rcases lt_or_gt_of_ne hne with ht | ht
  · exact mixed_lt h ht hj f hf
  · simp_rw [mul_comm (f (draw L N i _))]
    exact mixed_lt h ht hi f hf

end BitRace.EF.Criterion.Affine

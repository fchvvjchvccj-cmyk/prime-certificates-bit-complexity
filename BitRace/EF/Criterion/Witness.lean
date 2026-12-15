import Mathlib

/-! 已认证的素数幂阶只需一次非平凡性检查。由某个素因子获得大阶以后，
    利用互补因子的余类，允许较小的那个因子本身为合数。 -/

namespace BitRace.EF.Criterion

open Finset

variable {n q F x y u d k z r : ℕ}

theorem power_one_iff {d a e : ℕ} :
    (a : ZMod d) ^ e = 1 ↔ a ^ e ≡ 1 [MOD d] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]

/-- 即使 n 有重因子，非平凡的 q 次单位根也不能在所有素因子上退化为 1。
    几何和与 n 互素时，消去几何和就得到矛盾。 -/
theorem visible_root (hqn : ¬ q ∣ n) (hq : q.Prime) (hx : 0 < x)
    (hp : x ^ q ≡ 1 [MOD n]) (hne : ¬ x ≡ 1 [MOD n]) :
    ∃ d : ℕ, d.Prime ∧ d ∣ n ∧ ¬ x ≡ 1 [MOD d] := by
  by_contra! h
  let S := ∑ i ∈ range q, x ^ i
  have hc : n.Coprime S := by
    apply Nat.coprime_of_dvd
    intro d hd hv hs
    have he : S ≡ q [MOD d] := by
      calc
        S ≡ ∑ i ∈ range q, 1 ^ i [MOD d] := Nat.ModEq.sum (fun i _ => (h d hd hv).pow i)
        _ = q := by simp
    have h₀ : d ∣ q := (he.dvd_iff (dvd_refl _)).mp hs
    exact hqn (((Nat.prime_dvd_prime_iff_eq hd hq).mp h₀) ▸ hv)
  have he : S * (x - 1) + 1 = x ^ q := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ x from hx)] using geom_sum_mul_add (x - 1) q
  have hd : n ∣ x ^ q - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mp hp.symm
  rw [← he, Nat.add_sub_cancel] at hd
  exact hne ((Nat.modEq_iff_dvd' hx).mpr (hc.dvd_of_dvd_mul_left hd)).symm

/-- F=q^(r+1) 时不需要给出 gcd 证书。 -/
def PowerWitness (n q r y : ℕ) : Prop :=
  0 < y ∧ y < n ∧ y ^ (q ^ (r + 1)) ≡ 1 [MOD n] ∧ ¬ y ^ (q ^ r) ≡ 1 [MOD n]

theorem visible_order (hq : q.Prime) (hu : n = q ^ (r + 1) * u + 1)
    (he : PowerWitness n q r y) :
    ∃ d : ℕ, d.Prime ∧ d ∣ n ∧ q ^ (r + 1) ∣ d - 1 := by
  have hqn : ¬ q ∣ n := by
    rw [hu, pow_succ', mul_assoc, ← Nat.dvd_add_iff_right (dvd_mul_right _ _)]
    exact hq.not_dvd_one
  have hpow : (y ^ (q ^ r)) ^ q ≡ 1 [MOD n] := by
    rw [← pow_mul, ← pow_succ]
    exact he.2.2.1
  obtain ⟨d, hd, hv, hne⟩ := visible_root hqn hq (by have := he.1; positivity) hpow he.2.2.2
  have : Fact d.Prime := ⟨hd⟩
  have ht := power_one_iff.mpr (he.2.2.1.of_dvd hv)
  have hn : (y : ZMod d) ≠ 0 := by
    intro h
    rw [h, zero_pow (by have := hq.pos; positivity)] at ht
    exact zero_ne_one ht
  obtain ⟨i, hi, ho⟩ := (Nat.dvd_prime_pow hq).mp (orderOf_dvd_of_pow_eq_one ht)
  have hi' : i = r + 1 := by
    by_contra h
    have hm : orderOf (y : ZMod d) ∣ q ^ r := by rw [ho]; exact Nat.pow_dvd_pow q (by omega)
    exact hne (power_one_iff.mp (orderOf_dvd_iff_pow_eq_one.mp hm))
  rw [hi'] at ho
  exact ⟨d, hd, hv, ho ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)⟩

/-- 一对互补因子中，已知一个是 1 模 F 时另一个也一定是。 -/
theorem complement (h : F ∣ n - 1) (hd : F ∣ d - 1) (hd₀ : 0 < d) (hv : d ∣ n)
    (hn : 0 < n) : F ∣ n / d - 1 := by
  have h₁ : n / d ≡ n [MOD F] := by
    have hh := ((Nat.modEq_iff_dvd' (show 1 ≤ d from hd₀)).mpr hd).mul_right (n / d)
    rwa [one_mul, Nat.mul_div_cancel' hv] at hh
  exact (Nat.modEq_iff_dvd' (Nat.div_pos (Nat.le_of_dvd hn hv) hd₀)).mp
    (((Nat.modEq_iff_dvd' hn).mpr h).trans h₁.symm)

/-- 小除数可以不是素数。仅有一个素因子的阶够大就足够。 -/
theorem small_divisor (hn : 2 ≤ n) (hnp : ¬ n.Prime) (hu : n = F * u + 1)
    (hd : d.Prime) (hv : d ∣ n) (hf : F ∣ d - 1) :
    ∃ a : ℕ, 1 < a ∧ a ∣ n ∧ a ^ 2 ≤ n ∧ F ∣ a - 1 := by
  have h₁ : 1 < n / d := by
    have he := Nat.mul_div_cancel' hv
    have h₀ := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n) hv) hd.pos
    by_contra! h
    rw [show n / d = 1 by omega, mul_one] at he
    exact hnp (he ▸ hd)
  have h₂ := Nat.mul_div_cancel' hv
  have h₃ : F ∣ n - 1 := by rw [hu, Nat.add_sub_cancel]; exact dvd_mul_right _ _
  rcases le_total d (n / d) with h | h
  · exact ⟨d, hd.one_lt, hv, by rw [sq]; exact (Nat.mul_le_mul_left d h).trans h₂.le, hf⟩
  · exact ⟨n / d, h₁, Nat.div_dvd_of_dvd hv,
      by rw [sq]; exact (Nat.mul_le_mul_right _ h).trans h₂.le,
      complement h₃ hf hd.pos hv (by omega)⟩

end BitRace.EF.Criterion

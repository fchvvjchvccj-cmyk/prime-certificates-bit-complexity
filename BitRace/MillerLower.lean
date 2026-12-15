module

public import BitRace.Miller
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-! A uniform strict lower bound for the Miller term of the bit race. -/

@[expose] public section

namespace BitRace

private theorem prime_not_three_dvd {p : ℕ} (hp : p.Prime) (h : 3 < p) : ¬ 3 ∣ p := by
  intro hd
  have := hp.eq_one_or_self_of_dvd 3 hd
  omega

/-- Shift Bertrand's interval by one when its first candidate is not divisible by 3.
In that case the only odd candidate past the requested interval is divisible by 3. -/
private theorem interior_prime {k : ℕ} (hk : 4 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ 2 ^ k + 1 < p ∧ p < 2 ^ (k + 1) := by
  rw [pow_succ]
  have hbig := Nat.lt_two_pow_self (n := k)
  have hn : ¬ 3 ∣ 2 ^ k := fun h =>
    (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  by_cases h : 3 ∣ 2 ^ k + 1
  · obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k) (by omega)
    have := prime_not_three_dvd hp (by omega)
    have ho := hp.eq_two_or_odd
    exact ⟨p, hp, by omega, by omega⟩
  · obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k + 1) (by omega)
    have h3 := prime_not_three_dvd hp (by omega)
    have ho := hp.eq_two_or_odd
    refine ⟨p, hp, hl, ?_⟩
    by_contra! hge
    have he : p = 2 ^ k * 2 + 1 := by omega
    apply h3
    rw [Nat.dvd_iff_mod_eq_zero, he, Nat.add_mod, Nat.mul_mod]
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at h
    have hm : 2 ^ k % 3 = 1 := by
      have hne : 2 ^ k % 3 ≠ 2 := by
        intro ht
        rw [ht] at h
        exact h rfl
      omega
    rw [hm]

/-- Between consecutive powers of two, division by a dividing power of two
leaves at least two. Only this weak bound on the odd part is needed. -/
private theorem odd_part_size {k p : ℕ} (hl : 2 ^ k + 1 < p) (hu : p < 2 ^ (k + 1)) :
    1 < ((p - 1) / 2 ^ ((p - 1).factorization 2)).size := by
  let v := (p - 1).factorization 2
  have hd : 2 ^ v ∣ p - 1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hv : v ≤ k := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have h₂ := Nat.le_of_dvd (by omega) hd
    omega
  apply Nat.lt_size.mpr
  change 2 ≤ (p - 1) / 2 ^ v
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  by_contra! h
  have he := Nat.mul_le_mul_right (2 ^ v) (show (p - 1) / 2 ^ v ≤ 1 by omega)
  rw [Nat.div_mul_cancel hd, one_mul] at he
  omega

private theorem cap_lower {k p : ℕ} (hk : 4 ≤ k) (hl : 2 ^ k + 1 < p) :
    k + 3 ≤ min (p - 2) ⌊2 * (Real.log p) ^ 2⌋₊ := by
  refine le_min ?_ (Nat.le_floor ?_)
  · have ht := Nat.lt_two_pow_self (n := k - 1)
    have he : 2 ^ k = 2 ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  · have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this
      linarith
    have he : (2 : ℝ) ^ k ≤ p := by exact_mod_cast (show 2 ^ k ≤ p by omega)
    have hp := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at hp
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hb : (k : ℝ) / 2 ≤ Real.log p := by
      linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k)]
    push_cast
    nlinarith [sq_nonneg ((k : ℝ) - 4)]

/-- Every bit length from five onward admits a strict Miller witness. -/
theorem exists_miller_gt_sq (b : ℕ) (hb : 5 ≤ b) :
    ∃ p : ℕ, p.Prime ∧ p.size = b ∧ b ^ 2 < miller p := by
  obtain _ | k := b
  · omega
  have hk : 4 ≤ k := by omega
  obtain ⟨p, hp, hl, hu⟩ := interior_prime hk
  have hsize : p.size = k + 1 :=
    le_antisymm (Nat.size_le.mpr hu) (Nat.lt_size.mpr (by omega) : k < p.size)
  refine ⟨p, hp, hsize, ?_⟩
  have hcap := cap_lower hk hl
  have hd := odd_part_size hl hu
  unfold miller
  dsimp only
  rw [hsize, pow_two]
  apply Nat.mul_lt_mul_of_pos_right _ (by omega)
  exact lt_of_lt_of_le (show k + 1 < (k + 2) * 1 by omega)
    (Nat.mul_le_mul (by omega) (by omega))

/-- C in the form consumed by the existing assembly theorem. -/
theorem millerWitness (b : ℕ) (hb : 65 ≤ b) : MillerWitness b := by
  obtain ⟨p, hp, hs, hm⟩ := exists_miller_gt_sq b (by omega)
  exact ⟨p, hp, hs, hm.le⟩

/-- The comparison clause now needs just B and F at this bit length. -/
theorem millerComparison_of_bounds {M : Machines} {b : ℕ} (h : 65 ≤ b)
    (hb : AffordablePath b) (hf : GeneratorBound M b) :
    ∃ p : ℕ, p.Prime ∧ p.size = b ∧
      ∀ r : ℕ, r.Prime → r.size = b → M.G r < (miller p : ℚ) :=
  millerComparison (millerWitness b h) hb hf

end BitRace

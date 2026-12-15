import BitRace.EF.Criterion.Affine

/-! 对两字步进序列做有限的二阶矩计算。失败事件包括没找到候选和任一坏候选出现。
    后者刻意高估首个候选失败的概率。 -/

namespace BitRace.EF.Criterion.Affine

open Finset

variable {L N : ℕ} [NeZero L] [NeZero N]

def hit (A : Finset (ZMod N)) (a : ZMod N) : ℚ := if a ∈ A then 1 else 0

def rate (A : Finset (ZMod N)) : ℚ := A.card / (N : ℚ)

def centered (A : Finset (ZMod N)) (a : ZMod N) : ℚ := hit A a - rate A

omit [NeZero N] in
private theorem sum_hit (A : Finset (ZMod N)) [Fintype (ZMod N)] :
    ∑ a, hit A a = A.card := by
  simp [hit]

private theorem sum_centered (A : Finset (ZMod N)) : ∑ a, centered A a = 0 := by
  have h₀ : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [centered, sum_sub_distrib, sum_hit, rate, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul]
  field_simp
  ring

private theorem sum_square (A : Finset (ZMod N)) : ∑ a, centered A a ^ 2 ≤ A.card := by
  have he (a : ZMod N) :
      centered A a ^ 2 = hit A a - 2 * rate A * centered A a - rate A ^ 2 := by
    simp only [centered, hit]
    split <;> ring
  simp only [he, sum_sub_distrib, sum_hit, ← mul_sum, sum_centered, mul_zero,
    sub_zero, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  exact sub_le_self _ (by positivity)

def count (L : ℕ) (A : Finset (ZMod N)) (o : Seed L N) : ℚ :=
  ∑ i ∈ range L, hit A (draw L N i o)

def delta (L : ℕ) (A : Finset (ZMod N)) (o : Seed L N) : ℚ :=
  ∑ i ∈ range L, centered A (draw L N i o)

theorem first_moment (L : ℕ) [NeZero L] (A : Finset (ZMod N)) :
    (∑ o : Seed L N, count L A o) = ((L : ℚ) * N) ^ 2 * L * rate A := by
  have h₀ : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold count
  rw [sum_comm]
  simp only [marginal, sum_hit, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, rate]
  field_simp

/-- 不同轮次的中心化交叉项为零。同轮次的指示量方差至多是它的均值。 -/
theorem second_moment (h : ∀ d : ℕ, 0 < d → d < L → Nat.gcd d (L * N) ∣ L)
    (A : Finset (ZMod N)) :
    (∑ o : Seed L N, delta L A o ^ 2) ≤ ((L : ℚ) * N) ^ 2 * L * rate A := by
  have h₀ : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  let f (i : ℕ) (o : Seed L N) := centered A (draw L N i o)
  have he (o : Seed L N) : delta L A o ^ 2 =
      ∑ i ∈ range L, ∑ j ∈ range L, f i o * f j o := by
    simp only [← mul_sum, ← sum_mul, f, delta, pow_two]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range L, (L * N : ℕ) * (L : ℚ) * A.card := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm, sum_eq_single_of_mem i hi]
      · simp_rw [← pow_two]
        exact (marginal L i (fun a => centered A a ^ 2)).le.trans
          (mul_le_mul_of_nonneg_left (sum_square A) (by positivity))
      · intro j hj hne
        exact mixed h (mem_range.mp hi) (mem_range.mp hj) (Ne.symm hne) _ (sum_centered A)
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, rate]
      field_simp

def Strong (L : ℕ) (A B : Finset (ZMod N)) (o : Seed L N) : Prop :=
  (∃ i < L, draw L N i o ∈ A) ∧ ∀ i < L, draw L N i o ∉ B

open scoped Classical in
noncomputable def failed (L : ℕ) [NeZero L] (A B : Finset (ZMod N)) : Finset (Seed L N) :=
  univ.filter (fun o => ¬ Strong L A B o)

private theorem majorant (A B : Finset (ZMod N)) (ha : 0 < rate A) (o : Seed L N) :
    (if o ∈ failed L A B then (1 : ℚ) else 0) ≤
      delta L A o ^ 2 / ((L : ℚ) * rate A) ^ 2 + count L B o := by
  classical
  have hl : 0 < (L : ℚ) := by exact_mod_cast NeZero.pos L
  have hc : 0 ≤ count L B o :=
    sum_nonneg fun i _ => by unfold hit; split <;> norm_num
  have hd : 0 ≤ delta L A o ^ 2 / ((L : ℚ) * rate A) ^ 2 := by positivity
  split
  · rename_i hf
    have h := (mem_filter.mp hf).2
    by_cases h₁ : ∃ i < L, draw L N i o ∈ A
    · have h₂ : ¬ ∀ i < L, draw L N i o ∉ B := fun h₂ => h ⟨h₁, h₂⟩
      push Not at h₂
      obtain ⟨i, hi, hb⟩ := h₂
      refine le_add_of_nonneg_of_le hd ?_
      have hs : hit B (draw L N i o) ≤ count L B o :=
        single_le_sum (f := fun j => hit B (draw L N j o))
          (fun _ _ => by unfold hit; split <;> norm_num) (mem_range.mpr hi)
      simpa [hit, hb] using hs
    · have he : delta L A o = -((L : ℚ) * rate A) := by
        unfold delta
        calc
          _ = ∑ _i ∈ range L, -rate A := by
            apply sum_congr rfl
            intro i hi
            have hz : draw L N i o ∉ A := fun hi' => h₁ ⟨i, mem_range.mp hi, hi'⟩
            simp [centered, hit, hz]
          _ = _ := by simp
      rw [he, neg_sq, div_self (by positivity)]
      exact le_add_of_nonneg_right hc
  · exact add_nonneg hd hc

/-- 真实首命中选择的失败集合包含于此处的高估集合。 -/
theorem failure_bound (h : ∀ d : ℕ, 0 < d → d < L → Nat.gcd d (L * N) ∣ L)
    (A B : Finset (ZMod N)) (ha : 0 < rate A) :
    ((failed L A B).card : ℚ) ≤ ((L : ℚ) * N) ^ 2 * (1 / (L * rate A) + L * rate B) := by
  have hl : 0 < (L : ℚ) := by exact_mod_cast NeZero.pos L
  have hs := sum_le_sum (s := univ) (fun o _ => majorant A B ha (L := L) o)
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one,
    sum_add_distrib, ← sum_div, first_moment] at hs
  refine hs.trans ((add_le_add_left (div_le_div_of_nonneg_right
    (second_moment h A) (sq_nonneg _)) _).trans ?_)
  apply le_of_eq
  field_simp

end BitRace.EF.Criterion.Affine

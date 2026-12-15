import BitRace.EF.Criterion.Retry

/-! 一个接近时限时可用的参数组。筛选 W 位候选须用位复杂度多项式的判素子程序，
    这里没有把筛选、计算阶或取得因子视为一步。 -/

namespace BitRace.EF.Criterion.Sampler

open Window

variable {k b p q u r : ℕ}

def halfDigits (b : ℕ) := (b.size + 1) / 2

private theorem half_pow (r : ℕ) (hr : 8 ≤ r) : r ≤ 2 ^ (r / 2) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hs : r < 10
    · interval_cases r <;> decide
    have h := ih (r - 2) (by omega) (by omega)
    rw [show r / 2 = (r - 2) / 2 + 1 by omega, pow_succ]
    omega

private theorem enough (hr : 2 * k.size + 20 ≤ r) : 1024 * k * r ≤ 2 ^ r := by
  calc
    _ ≤ 2 ^ 10 * 2 ^ k.size * 2 ^ (r / 2) := by
      have hl := (Nat.lt_size_self k).le
      have hh := half_pow r (by omega)
      rw [show (1024 : ℕ) = 2 ^ 10 by decide]
      gcongr
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem lengths (hr : r = halfDigits b) (hr' : 1 ≤ r) :
    b < 2 ^ (2 * r) ∧ 2 ^ (2 * r) ≤ 4 * b := by
  unfold halfDigits at hr
  constructor
  · exact (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      _ ≤ 2 ^ (2 + (b.size - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
        exact Nat.mul_le_mul_left 4 (Nat.lt_size.mp (by omega))

/-- 长度、失败和最坏轮数的同一组估计，最坏至多 8 b^(3/2) 轮。 -/
theorem thresholds (hk : 2 ≤ k) (hr : r = halfDigits b) (hr' : 2 * k.size + 20 ≤ r) :
    let s := 3 * r
    let w := Seeds.seedWidth k (2 * s)
    65 ≤ b ∧ 24 * k * (2 * s) ≤ scale k b ∧ 4 * k < 2 ^ scale k b ∧
      b ≤ 2 ^ ((2 * k + 2) * (2 * s)) ∧ w < b ∧ 2 * span s w ≤ b ∧
      (6 * w + 12) * (2 * b) ≤ 2 ^ s ∧ (2 ^ s) ^ 2 ≤ 64 * b ^ 3 := by
  have h₀ : 1 ≤ r := by omega
  obtain ⟨hl, hu⟩ := lengths hr h₀
  have he := enough hr'
  have ha : (1024 * k * r) ^ 2 ≤ 4 * b := by
    refine (Nat.pow_le_pow_left he 2).trans ?_
    rwa [← pow_mul, mul_comm r 2]
  have hs : k ≤ k * r := Nat.le_mul_of_pos_right _ h₀
  have ht : r ≤ k * r := Nat.le_mul_of_pos_left _ (by omega)
  have h₁ : 2000 * (k * r) ^ 2 ≤ b := by nlinarith only [ha, sq_nonneg (k * r)]
  have h₂ := h₁.trans (scale_bounds hk b).1
  have hx : 24 * k * (2 * (3 * r)) ≤ scale k b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * k by omega)
    nlinarith only [h₂, Nat.mul_le_mul hs (le_refl (k * r))]
  have hy : 2000 * (k * r) ≤ b := by
    have hh : k * r ≤ (k * r) ^ 2 := Nat.le_self_pow (by decide) _
    exact (Nat.mul_le_mul_left _ hh).trans h₁
  dsimp only [Seeds.seedWidth, span]
  refine ⟨by omega, hx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (by nlinarith only [hx, hk, hs] : 4 * k ≤ scale k b)
      (Nat.lt_two_pow_self)
  · exact hl.le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  · nlinarith only [hy, ht, h₀]
  · nlinarith only [hy, ht]
  · rw [show 3 * r = r + 2 * r by omega, pow_add]
    rw [← mul_assoc, mul_comm _ b, mul_comm (2 ^ r)]
    exact Nat.mul_le_mul hl.le (by nlinarith only [he, ht, h₀])
  · have h := Nat.pow_le_pow_left hu 3
    rw [← pow_mul, mul_pow] at h
    rw [← pow_mul, show 3 * r * 2 = 2 * r * 3 by ring]
    exact h

/-- 在已找到大素数因子的分支，只留下实际后端与机器计时前提。 -/
theorem near (P : Candidate) {t : ℕ → Bits → ℕ} (hk : 2 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hu : p = q * u + 1) (hf : (2 ^ scale k p.size) ^ (k + 2) ≤ q)
    (hr : r = halfDigits p.size) (hr' : 2 * k.size + 20 ≤ r)
    (ht : ∀ a ∈ P.M.Z p, t p a + 1 < CM.V p.size)
    (hg : ∀ a ∈ P.M.Z p, P.M.g p a ≤ t p a + span (3 * r) (Seeds.seedWidth k (2 * (3 * r))))
    (backend : let s := 3 * r
               let w := Seeds.seedWidth k (2 * s)
               ∀ (o : Coins s w) (i : ℕ), First s w o i →
                 ExactOrder p q (entry s w i o ^ u % p) → tape s w o ∈ P.M.ok p) :
    Pays P p.size p := by
  obtain ⟨hb, hz, _, hb', hw, hsave, herr, _⟩ := thresholds hk hr hr'
  exact sampler_pays hk (by omega : 0 < 3 * r) hz hp hq hb hb' (scale_bounds hk p.size).2
    (scale_fits hk p) hf hu rfl (Nat.lt_size.mp hw) hsave herr ht hg backend

end BitRace.EF.Criterion.Sampler

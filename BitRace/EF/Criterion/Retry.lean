import BitRace.EF.Criterion.Coins

/-!
F 的接口。先允许成功和失败使用不同上界，再给出靠近 V 时的一组方便参数。
转接时仍需同一候选的 D、制证上界、重放计时和所有叶的 E。
-/

namespace BitRace.EF.Criterion

open Finset

variable {P : Candidate} {b p : ℕ} {t : ℕ → Bits → ℕ}

def Pays (P : Candidate) (b p : ℕ) : Prop :=
  (∑ z ∈ P.M.Z p, weight z * (P.M.g p z : ℚ)) <
    (CM.U b : ℚ) * ∑ z ∈ P.M.ok p, weight z

/-- 成功与失败可以分别估价。失败时应包括之前所有筛选和已复制的全部随机位。 -/
theorem split_cost {G H : ℕ} (ok : ∀ z ∈ P.M.ok p, P.M.g p z ≤ G)
    (fail : ∀ z ∈ P.M.Z p, z ∉ P.M.ok p → P.M.g p z ≤ H)
    (h : let a := ∑ z ∈ P.M.ok p, weight z
         (1 - a) * (H : ℚ) < a * ((CM.U b : ℚ) - G)) : Pays P b p := by
  have sub : P.M.ok p ⊆ P.M.Z p := filter_subset _ _
  have hw := sum_sdiff (f := weight) sub
  rw [(P.generator p).1] at hw
  unfold Pays
  rw [← sum_sdiff sub]
  refine lt_of_le_of_lt (add_le_add
    (sum_le_sum (g := fun z => weight z * (H : ℚ)) ?_)
    (sum_le_sum (g := fun z => weight z * (G : ℚ)) ?_)) ?_
  · intro z hz
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (fail z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2)) (weight_pos z).le
  · intro z hz
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ok z hz)) (weight_pos z).le
  · rw [← sum_mul, ← sum_mul, eq_sub_of_add_eq hw]
    linarith only [h]

theorem gap (hb : 65 ≤ b) : CM.V b + b ≤ CM.U b := by
  rw [CM.V_step hb, CM.U_step hb, Nat.mul_sub, Nat.mul_one]
  have h := Nat.le_mul_of_pos_right b (show 0 < CM.q b by unfold CM.q; omega)
  have := CM.V_le_U (CM.q b)
  omega

/-- 若每叶都能过 E，只要额外复制不超过半个位长，失败质量至多 1/(2b)，
    即使最慢失败与成功耗时相同，也能严格过 F。 -/
theorem pay_near_limit (hb : 65 ≤ b) (ht : ∀ z ∈ P.M.Z p, t p z + 1 < CM.V b)
    (hg : ∀ z ∈ P.M.Z p, 2 * P.M.g p z ≤ 2 * t p z + b)
    (hs : 1 - 1 / (2 * (b : ℚ)) ≤ ∑ z ∈ P.M.ok p, weight z) : Pays P b p := by
  have hp : 0 < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  have hu : (CM.U b : ℚ) ≤ (b : ℚ) ^ 2 := by exact_mod_cast CM.U_le_square hb
  have hu' : (CM.U b : ℚ) / (2 * b) ≤ (b : ℚ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hu]
  let C := (CM.U b : ℚ) - (b : ℚ) / 2
  unfold Pays
  calc
    _ < ∑ z ∈ P.M.Z p, weight z * C := by
      have hne : (P.M.Z p).Nonempty := by
        by_contra! h
        have h₀ := (P.generator p).1
        rw [h, sum_empty] at h₀
        norm_num at h₀
      apply sum_lt_sum_of_nonempty hne
      intro z hz
      apply mul_lt_mul_of_pos_left _ (weight_pos z)
      have hc : 2 * P.M.g p z + b < 2 * CM.U b := by
        have := gap hb
        have := ht z hz
        have := hg z hz
        omega
      have hc' : 2 * (P.M.g p z : ℚ) + b < 2 * (CM.U b : ℚ) := by exact_mod_cast hc
      unfold C
      linarith only [hc']
    _ = C := by rw [← sum_mul, (P.generator p).1, one_mul]
    _ ≤ (CM.U b : ℚ) * (1 - 1 / (2 * (b : ℚ))) := by
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
      exact sub_le_sub_left hu' _
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- 在大素因子分支，后端只需保证首个通过投影的候选能完成全部工作。
    失败上界包含整片叶，故不需要另作“失败总能及时发现”的假设。 -/
theorem sampler_pays {k s w z q u : ℕ} (hk : 2 ≤ k) (hs : 0 < s) (hz : 24 * k * (2 * s) ≤ z)
    (hp : p.Prime) (hq : q.Prime) (hb : 65 ≤ p.size)
    (hb' : p.size ≤ 2 ^ ((2 * k + 2) * (2 * s)))
    (hc : 4 * k * z < p.size + 4 * k) (hn : p < (2 ^ z) ^ (4 * k))
    (hf : (2 ^ z) ^ (k + 2) ≤ q) (hu : p = q * u + 1)
    (he : w = Seeds.seedWidth k (2 * s)) (hw : 2 ^ w ≤ p)
    (hsave : 2 * Sampler.span s w ≤ p.size) (herr : (6 * w + 12) * (2 * p.size) ≤ 2 ^ s)
    (ht : ∀ a ∈ P.M.Z p, t p a + 1 < CM.V p.size)
    (hg : ∀ a ∈ P.M.Z p, P.M.g p a ≤ t p a + Sampler.span s w)
    (backend : ∀ (o : Sampler.Coins s w) (i : ℕ), Sampler.First s w o i →
      ExactOrder p q (Sampler.entry s w i o ^ u % p) → Sampler.tape s w o ∈ P.M.ok p) :
    Pays P p.size p := by
  apply pay_near_limit hb ht
  · intro a ha
    have := hg a ha
    omega
  · have hex := Sampler.failure_count hk hs hz hp hb' hc hn hf hu he
    have hrate : (6 * (w : ℚ) + 12) / 2 ^ s ≤ 1 / (2 * (p.size : ℚ)) := by
      have : 0 < (p.size : ℚ) := by exact_mod_cast (show 0 < p.size by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast herr
    refine (sub_le_sub_left hrate 1).trans (Sampler.success_mass hex ?_).le
    intro o ho
    obtain ⟨i, hi, he⟩ := Sampler.first_works hp hq hu hw ho
    exact backend o i hi he

theorem frozen_of_payments (hr : ReplayTiming P.M t)
    (he : TimeJob (fun n z => t n z + 1) (fun n z => z ∈ P.M.Z n))
    (hf : ∃ f, ∀ b ≥ f, ∀ p : ℕ, p.Prime → p.size = b → Pays P b p) : D3.Frozen := by
  obtain ⟨f, hf⟩ := hf
  refine frozen_of_jobs ((verifierJob_iff_leaves P hr).mpr he) ⟨f, ?_⟩
  intro b hb p hp hs
  exact ⟨P.M.g p, fun z hz => ⟨_, ((P.generator p).2.2.1 z hz).1⟩, hf b hb p hp hs⟩

end BitRace.EF.Criterion

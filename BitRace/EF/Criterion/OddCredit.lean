import BitRace.EF.Criterion.Parameters
import BitRace.ReplayRace

/-! 对接重放编译器。在得到完整候选前直接在奇数树上证明收益，不借用 D 的完备性。 -/

namespace BitRace.EF.Criterion.OddCredit

open BitRace.Replay Finset

variable {S : Type} {b p k s w u : ℕ} {T : Tree}

/-- 两套接口的程序、机器、叶集和时间函数逐项相同。 -/
theorem timing {h : ℕ} (P : Plan S) (e : Addr S ≃ Fin (h+1)) :
    ReplayTiming (P.machine e) (fun n z => (P.tree n).time z) :=
  ⟨(replay_timing P e).1, (replay_timing P e).2⟩

def Fast (T : Tree) (b : ℕ) : Prop := ∀ z ∈ T.leaves, T.time z + 2 < CM.V b

def Short (T : Tree) (b : ℕ) : Prop := ∀ z ∈ T.leaves, 2 * z.length ≤ b

/-- 给已读过首位的奇数分支补上一个确定性时钟，再用原重放定理。 -/
theorem reject_iff (hb : 65 ≤ b) :
    (∀ c : Bits, c.length ≤ budget b → T.accept c = false → T.time c + 2 < CM.V b) ↔
      Fast T b := by
  simpa only [Tree.accept, Tree.time, Tree.leaves, Fast] using
    (Tree.tick T).rejection_complete hb

theorem tail_cost {z : Bits} (hz : z ∈ T.leaves) (v : Bool) :
    T.accept (z ++ [v]) = false ∧ T.time (z ++ [v]) + 2 = T.time z + 2 := by
  obtain ⟨ht, ha⟩ := Tree.extend_leaf hz [v]
  simp [ht, ha]

theorem credit_iff (T : Tree) (b : ℕ) :
    1 < Tree.credit (CM.U b) T ↔
    (∑ z ∈ T.leaves, weight z * ((T.time z + 1 + z.length : ℕ) : ℚ)) <
      (CM.U b : ℚ) * T.mass := by
  have he (z : Bits) : weight z * ((T.time z + 1 + z.length : ℕ) : ℚ) =
      weight z * (T.cost z : ℚ) + weight z := by
    simp only [Tree.cost, Nat.cast_add, Nat.cast_one]
    ring
  simp only [he, sum_add_distrib, Tree.mass_one, Tree.credit_exact]
  constructor <;> intro h <;> linarith

/-- 除了树自身的成本，这里还单独支付首位读取。失败叶无折扣。 -/
theorem near_limit (hb : 65 ≤ b) (ht : Fast T b) (hl : Short T b)
    (hm : 1 - 1 / (2 * (b : ℚ)) ≤ T.mass) : 1 < Tree.credit (CM.U b) T := by
  have hp : 0 < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  have hu : (CM.U b : ℚ) ≤ (b : ℚ) ^ 2 := by exact_mod_cast CM.U_le_square hb
  have hu' : (CM.U b : ℚ) / (2 * b) ≤ (b : ℚ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hu]
  let C := (CM.U b : ℚ) - (b : ℚ) / 2
  rw [credit_iff]
  calc
    _ < ∑ z ∈ T.leaves, weight z * C := by
      obtain ⟨w, hw, _⟩ := T.peak_spec.2
      apply sum_lt_sum_of_nonempty ⟨w,hw⟩
      intro z hz
      apply mul_lt_mul_of_pos_left _ (weight_pos z)
      have h₀ : 2 * (T.time z + 1 + z.length) + b < 2 * CM.U b := by
        have := gap hb
        have := ht z hz
        have := hl z hz
        omega
      have hc : 2 * ((T.time z + 1 + z.length : ℕ) : ℚ) + b < 2 * (CM.U b : ℚ) :=
        by exact_mod_cast h₀
      unfold C
      linarith only [hc]
    _ = C := by rw [← sum_mul, Tree.mass_one, one_mul]
    _ ≤ (CM.U b : ℚ) * (1 - 1 / (2 * (b : ℚ))) := by
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
      exact sub_le_sub_left hu' _
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- 允许未覆盖的字对进入其他分支。好字对必须以这些完整位串接受。 -/
theorem mass_lower
    (hs : 2 ^ s * (Sampler.exceptions p u s w).card < 2 ^ Sampler.span s w * (6 * w + 12))
    (h : ∀ o, Sampler.Works p u s w o → T.accept (Sampler.tape s w o) = true) :
    1 - (6 * w + 12 : ℚ) / 2 ^ s < T.mass := by
  have h₀ : ((Sampler.exceptions p u s w).card : ℚ) / 2 ^ Sampler.span s w <
      (6 * w + 12 : ℚ) / 2 ^ s := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_comm, mul_comm _ (2 ^ Sampler.span s w)]
    exact_mod_cast hs
  refine (sub_lt_sub_left h₀ 1).trans_le ?_
  rw [← Sampler.good_mass]
  unfold Tree.mass
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (weight_pos _).le)
  intro z hz
  obtain ⟨o, ho, rfl⟩ := mem_image.mp hz
  have ha := h o (Sampler.not_mem_iff.mp (mem_compl.mp ho))
  exact mem_filter.mpr ⟨Tree.accepted_leaf ha, ha⟩

/-- 全零选择不属于好字对，可在该叶上无损改试底数 2。 -/
theorem reserved (p u s w : ℕ) :
    ¬ Sampler.Works p u s w (0,0) := by
  intro h
  obtain ⟨i, _, ha⟩ := h.1
  obtain ⟨a, ha, he⟩ := mem_image.mp ha
  have h₀ : (a : ZMod (2 ^ w)) = 0 := by
    simpa [Affine.draw, Affine.high] using he
  have h₁ := (ZMod.natCast_eq_zero_iff _ _).mp h₀
  obtain ⟨hp, hs⟩ := mem_primesAt.mp ha
  exact (Nat.size_le.mp hs.le).not_ge (Nat.le_of_dvd hp.pos h₁)

end BitRace.EF.Criterion.OddCredit

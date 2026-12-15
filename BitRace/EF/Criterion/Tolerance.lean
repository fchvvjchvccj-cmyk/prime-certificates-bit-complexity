import BitRace.EF.Criterion.OddCredit

/-!
只给一组成功叶的长度及总质量即可。其余叶可以拒绝，可以转到更长的备选分支，
也可以再次抽样。两部分沿用同一棵树的实际读、写、停机、失败成本。
-/

namespace BitRace.EF.Criterion.OddCredit

open BitRace.Replay Finset

variable {T : Tree} {b : ℕ} {G : Finset Bits}

theorem subset_profit (hb : 256 ≤ b) (ht : Fast T b)
    (hg : ∀ z ∈ G, T.accept z = true ∧ z.length ≤ b)
    (hm : 1 - 1 / (8 * (b : ℚ)) ≤ ∑ z ∈ G, weight z) :
    1 < Tree.credit (CM.U b) T := by
  let α := ∑ z ∈ G, weight z
  have hsub : G ⊆ T.leaves := fun z hz => Tree.accepted_leaf (hg z hz).1
  have hu : α ≤ T.mass := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (weight_pos _).le)
    intro z hz
    exact mem_filter.mpr ⟨hsub hz,(hg z hz).1⟩
  have he : (∑ z ∈ T.leaves \ G, weight z) + α = 1 :=
    (sum_sdiff hsub).trans T.mass_one
  have hmax (z : Bits) (hz : z ∈ T.leaves) :
      ((T.time z + 1 + z.length : ℕ) : ℚ) < 2 * (CM.U b : ℚ) := by
    have := ht z hz
    have := Tree.leaf_length hz
    have := CM.V_le_U b
    exact_mod_cast (show T.time z + 1 + z.length < 2 * CM.U b by omega)
  have hlow (z : Bits) (hz : z ∈ G) :
      ((T.time z + 1 + z.length : ℕ) : ℚ) < (CM.U b : ℚ) - (b : ℚ) / 2 := by
    have := ht z (hsub hz)
    have := (hg z hz).2
    have := (CM.gap_bounds (show 65 ≤ b by omega)).1
    have := CM.U_eq_V_add_gap b
    have aux : 2 * ((T.time z + 1 + z.length : ℕ) : ℚ) + b < 2 * (CM.U b : ℚ) :=
      by exact_mod_cast (show 2 * (T.time z + 1 + z.length) + b < 2 * CM.U b by omega)
    linarith only [aux]
  have hb' : (256 : ℚ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b : ℚ) := by linarith
  have ha : 1 / 2 < α := by
    calc
      _ < 1 - 1 / (8 * (b : ℚ)) := by
        have : (1 : ℚ) / (8 * b) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      _ ≤ _ := hm
  have hpay : (1 - α) * (2 * (CM.U b : ℚ)) < α * ((b : ℚ) / 2) := by
    have hU : (CM.U b : ℚ) ≤ (b : ℚ) ^ 2 := by
      exact_mod_cast CM.U_le_square (by omega : 65 ≤ b)
    calc
      _ ≤ (1 / (8 * (b : ℚ))) * (2 * (CM.U b : ℚ)) :=
        mul_le_mul_of_nonneg_right (by unfold α; linarith only [hm]) (by positivity)
      _ ≤ (1 / (8 * (b : ℚ))) * (2 * (b : ℚ) ^ 2) := by gcongr
      _ = (1 / 2 : ℚ) * ((b : ℚ) / 2) := by field_simp; ring
      _ < _ := mul_lt_mul_of_pos_right ha (by positivity)
  rw [credit_iff, ← sum_sdiff hsub]
  refine lt_of_le_of_lt (add_le_add
    (sum_le_sum (g := fun z => weight z * (2 * (CM.U b : ℚ))) ?_)
    (sum_le_sum (g := fun z => weight z * ((CM.U b : ℚ) - (b : ℚ) / 2)) ?_)) ?_
  · intro z hz
    exact mul_le_mul_of_nonneg_left (hmax z (mem_sdiff.mp hz).1).le (weight_pos z).le
  · intro z hz
    exact mul_le_mul_of_nonneg_left (hlow z hz).le (weight_pos z).le
  · rw [← sum_mul, ← sum_mul, eq_sub_of_add_eq he]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (CM.U b : ℚ)))
    change (1 - α) * _ + α * _ < _
    linarith only [hpay]

end BitRace.EF.Criterion.OddCredit

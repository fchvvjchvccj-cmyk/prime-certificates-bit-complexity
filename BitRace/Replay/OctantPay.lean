import BitRace.BoxRace

/-! 仅选中的字调用昂贵后继，选中后失败同样允许全价。 -/
namespace BitRace.Octant
open Replay Finset

variable {b H s : ℕ} {t : Tree} {A : Finset Bits}

def lost (t : Tree) (A : Finset Bits) := A.filter fun z => ¬ t.accept z = true

theorem leakage (sub : A ⊆ t.leaves) :
    A.sum weight - t.mass ≤ (lost t A).sum weight := by
  have le : (A.filter fun z => t.accept z = true).sum weight ≤ t.mass := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => (EF.weight_pos z).le)
    intro z hz
    obtain ⟨mem,ok⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨sub mem,ok⟩
  have eq : (A.filter fun z => t.accept z = true).sum weight + (lost t A).sum weight =
      A.sum weight := sum_filter_add_sum_filter_not _ _ _
  linarith

theorem trial_bound (sub : A ⊆ t.leaves)
    (selected : ∀ z ∈ A, t.cost z ≤ H + 8 + s)
    (skip : ∀ z ∈ t.leaves, z ∉ A → t.cost z ≤ H + 4) :
    ∑ z ∈ t.leaves, weight z * t.cost z ≤ (H:ℚ)+4 + (A.sum weight)*(s+4:ℚ) := by
  let F (z : Bits) := weight z * (t.cost z : ℚ)
  have a : A.sum F ≤ (A.sum weight)*(H+8+s:ℚ) := by
    rw [sum_mul]
    exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      (by exact_mod_cast selected z hz) (EF.weight_pos z).le
  have r : (t.leaves \ A).sum F ≤ ((t.leaves \ A).sum weight)*(H+4:ℚ) := by
    rw [sum_mul]
    refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (EF.weight_pos z).le
    obtain ⟨mem,out⟩ := mem_sdiff.mp hz
    exact_mod_cast skip z mem out
  have norm : (t.leaves \ A).sum weight + A.sum weight = 1 :=
    (sum_sdiff sub).trans t.mass_one
  change t.leaves.sum F ≤ _
  rw [← sum_sdiff sub]
  apply (add_le_add r a).trans_eq
  rw [show (t.leaves \ A).sum weight = 1-A.sum weight by linarith only [norm]]
  ring

/-- 4b 支付额外失败的损耗，36 来自命中时八步和七类漏过时各至多四步。 -/
theorem pays (hb : 65 ≤ b) (sub : A ⊆ t.leaves)
    (portion : 1 ≤ 8*A.sum weight)
    (rare : 2*(b:ℚ)*(lost t A).sum weight < 1)
    (selected : ∀ z ∈ A, t.cost z ≤ H + 8 + s)
    (skip : ∀ z ∈ t.leaves, z ∉ A → t.cost z ≤ H + 4)
    (room : 8*H+4*b+36+s ≤ CM.U b) : t.Pays b := by
  have pos : (0:ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  have ne : 0 ≤ (lost t A).sum weight := sum_nonneg fun z _ => (EF.weight_pos z).le
  have up : (CM.U b:ℚ) ≤ (b:ℚ)^2 := by exact_mod_cast CM.U_le_square hb
  have fee : 2*(CM.U b:ℚ)*(A.sum weight-t.mass) < b := by
    nlinarith only [mul_lt_mul_of_pos_left rare pos, mul_le_mul_of_nonneg_right up ne,
      mul_le_mul_of_nonneg_left (leakage sub) (Nat.cast_nonneg (α := ℚ) (CM.U b))]
  have strict : 8*(H:ℚ)+4*b+36+s ≤ CM.U b := by exact_mod_cast room
  have credit := mul_le_mul_of_nonneg_right strict
    (show (0:ℚ) ≤ A.sum weight by linarith only [portion])
  have cost := trial_bound sub selected skip
  unfold Tree.Pays
  nlinarith only [cost,fee,credit,mul_le_mul_of_nonneg_left portion
    (show 0 ≤ 8*(H:ℚ)+4*b+32 by positivity)]

theorem room_e2 (hb : 2048 ≤ b) (room : 8*H+4*b+36+s ≤ CM.U b) :
    H+(8+s)+1 ≤ CM.V b + WordScan.width b := by
  have low := AffineBox.log_small b hb
  have high := Nat.size_le_size (Nat.sub_le b 4)
  have eq := CM.U_eq_V_add_gap b
  have gap := (CM.gap_bounds (b := b) (by omega)).2
  omega

theorem forward {K : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    8*Dispatch.fixed K b+4*b+36+11*b^2/20 ≤ CM.U b := by
  have h := Dispatch.Job.fixed_share hk (by omega : 236*69 ≤ K) hb
  have low := CM.two_sq_lt_three_V (by omega : 2048 ≤ b)
  have up := CM.V_le_U b
  have large : 131072*b ≤ b^2 := by nlinarith
  omega

end BitRace.Octant

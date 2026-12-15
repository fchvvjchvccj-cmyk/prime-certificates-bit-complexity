import BitRace.Replay.ReuseDepth

/-! A quantitative necessary condition for the fixed scanner. Expensive
paths cannot occupy more than two thirds plus a vanishing correction.
No independence between word cost and success is assumed. -/
namespace BitRace.ShortOrder.Prefix.Reuse
open Replay Finset

variable {b : ℕ} {t : Tree}

theorem spent (pay : t.Pays b) :
    ∑ z ∈ t.leaves, weight z * t.cost z < (CM.U b : ℚ) := by
  have h : t.mass ≤ 1 := by
    have ne : 0 ≤ t.bad.sum weight := Finset.sum_nonneg fun z _ => (EF.weight_pos z).le
    rw [Tree.bad_mass] at ne
    linarith
  exact pay.trans_le ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (mul_one _))

theorem expensive_mass (hb : 65 ≤ b) (pay : t.Pays b)
    (A : Finset Bits) (sub : A ⊆ t.leaves)
    (expensive : ∀ z ∈ A, b*(b-2) ≤ t.cost z) :
    3*(b : ℚ) * (A.sum weight) < 2*b+30 := by
  have bill : (b : ℚ)*(b-2) * (A.sum weight) < (CM.U b : ℚ) := by
    apply lt_of_le_of_lt _ (spent pay)
    rw [Finset.mul_sum]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ =>
      mul_nonneg (EF.weight_pos z).le (Nat.cast_nonneg _)))
    apply Finset.sum_le_sum
    intro z hz
    have le : (b : ℚ)*(b-2) ≤ t.cost z := by
      have h := Nat.cast_le (α := ℚ) |>.mpr (expensive z hz)
      rwa [Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ b),Nat.cast_ofNat] at h
    rw [mul_comm _ (weight z)]
    exact mul_le_mul_of_nonneg_left le (EF.weight_pos z).le
  have up : 3*(CM.U b : ℚ) ≤ 2*(b : ℚ)^2 + 24*b := by exact_mod_cast CM.U_upper b
  have hq : 65 ≤ (b : ℚ) := by exact_mod_cast hb
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (b : ℚ)-2)
  nlinarith only [bill,up,hq]

theorem cheap_mass (hb : 65 ≤ b) (pay : t.Pays b) :
    (b : ℚ) - 30 <
      3*(b : ℚ) * ((t.leaves.filter fun z => t.cost z < b*(b-2)).sum weight) := by
  let A := t.leaves.filter fun z => t.cost z < b*(b-2)
  let D := t.leaves.filter fun z => ¬ t.cost z < b*(b-2)
  have exp := expensive_mass hb pay D (filter_subset _ _)
    (fun _ h => le_of_not_gt (mem_filter.mp h).2)
  have add : A.sum weight + D.sum weight = 1 :=
    (sum_filter_add_sum_filter_not _ _ _).trans t.mass_one
  change (b : ℚ) - 30 < 3*(b : ℚ) * (A.sum weight)
  nlinarith only [exp,congrArg (fun y => 3*(b : ℚ)*y) add]

theorem rare_low {p K : ℕ} (hp : p.Prime) (hb : 131072 ≤ p.size)
    {D : Finset Bits} (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (low : ∀ z ∈ D, ¬ Dispatch.high K p z) :
    2*(p.size : ℚ) * (D.sum weight) < 1 := by
  have count := Marked.scaled_rare hp hb _ (Dispatch.scale_ne hp (by omega) K)
    len (fun z hz => le_of_not_gt (low z hz))
  let d := WordScan.width p.size
  have eq : D.sum weight = D.card / (2 : ℚ)^d := by
    calc
      _ = ∑ _z ∈ D, (1 : ℚ) / 2^d := Finset.sum_congr rfl fun z hz => by rw [weight,len z hz]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]
  rw [eq,← mul_div_assoc,div_lt_one (by positivity)]
  exact_mod_cast count

end BitRace.ShortOrder.Prefix.Reuse

import BitRace.Replay.FixedFloor

/-! The scanner pays for loading and pretesting on every leaf, including
rejected leaves. Account for these costs before estimating the fraction
of expensive continuation paths. -/
namespace BitRace.Dispatch

open Replay Finset ShortOrder.Prefix.Reuse
variable {K M p : ℕ}

noncomputable def tax (K : ℕ) : ℚ := 215/(2*(K:ℚ))

theorem tax_lower (hk : 16384 ≤ K) (hb : 8*K ≤ p) :
    28*(p:ℚ) + tax K * p^2 ≤ fixed K p := by
  have h : 215*(p:ℚ)^2 + 2*K*(28*(p:ℚ)) ≤ 2*K*(fixed K p:ℚ) := by
    exact_mod_cast fixed_lower hk hb
  have kp : 0 < (K:ℚ) := by exact_mod_cast (show 0 < K by omega)
  unfold tax
  rw [div_mul_eq_mul_div, add_comm, ← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith

theorem fraction {b H : ℕ} {h : ℚ} (hb : 65 ≤ b)
    (floor : 28*(b:ℚ) + tax K*b^2 ≤ H)
    (paid : (H:ℚ) + (b:ℚ)*(b-2)*h < CM.U b) :
    (b:ℚ)*h < (2/3-tax K)*b-18 := by
  have up : 3*(CM.U b:ℚ) ≤ 2*(b:ℚ)^2 + 24*b := by exact_mod_cast CM.U_upper b
  have hq : 65 ≤ (b:ℚ) := by exact_mod_cast hb
  have tn : 0 ≤ tax K := by unfold tax; positivity
  have tb := mul_nonneg tn (Nat.cast_nonneg (α := ℚ) b)
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (b:ℚ)-2)
  nlinarith only [floor,paid,up,hq,tb]

namespace Job
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S)

theorem spent_after (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size)
    (gen : ((J.core hk hm).tree p).Pays p.size) :
    (fixed K p.size : ℚ) +
      ∑ z ∈ ((J.core hk hm).tree p).leaves, weight z * J.charged p z < CM.U p.size := by
  have ho := no_even_prime hp (by omega)
  let t := (J.core hk hm).tree p
  have eq : ∑ z ∈ t.leaves, weight z * (t.cost z : ℚ) =
      (fixed K p.size : ℚ) + ∑ z ∈ t.leaves, weight z * J.charged p z := by
    calc
      _ = ∑ z ∈ t.leaves, (weight z * (fixed K p.size : ℚ) + weight z * J.charged p z) := by
        apply sum_congr rfl
        intro z hz
        have len := ((J.core hk hm).leaf p z).mp hz
        unfold t
        rw [J.exact_cost hk hm big ho len,Nat.cast_add,mul_add]
      _ = _ := by rw [sum_add_distrib,← sum_mul, t.mass_one, one_mul]
  exact eq.symm.trans_lt (spent gen)

theorem expensive_after (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size)
    (gen : ((J.core hk hm).tree p).Pays p.size)
    (A : Finset Bits) (sub : A ⊆ ((J.core hk hm).tree p).leaves)
    (expensive : ∀ z ∈ A, p.size*(p.size-2) ≤ J.charged p z) :
    (p.size : ℚ)*A.sum weight < (2/3-tax K)*p.size-18 := by
  apply fraction (by omega) (tax_lower hk (hm.trans big))
  apply lt_of_le_of_lt _ (J.spent_after hk hm hp big gen)
  apply add_le_add_right
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ =>
    mul_nonneg (EF.weight_pos z).le (Nat.cast_nonneg _)))
  apply Finset.sum_le_sum
  intro z hz
  have le : (p.size : ℚ)*(p.size-2) ≤ J.charged p z := by
    have h := Nat.cast_le (α := ℚ) |>.mpr (expensive z hz)
    rwa [Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ p.size),Nat.cast_ofNat] at h
  rw [mul_comm _ (weight z)]
  exact mul_le_mul_of_nonneg_left le (EF.weight_pos z).le

end Job
end BitRace.Dispatch

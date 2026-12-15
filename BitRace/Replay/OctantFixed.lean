import BitRace.Replay.OctantPay

namespace BitRace.Octant
open Replay Finset

variable {b H : ℕ} {t : Tree} {A : Finset Bits}

/-- 允许选中字中不足十六分之一付完整费用后失败。 -/
theorem fixed_rate {K : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ b)
    (sub : A ⊆ t.leaves) (portion : 8*A.sum weight = 1)
    (small : 128*(lost t A).sum weight ≤ 1)
    (selected : ∀ z ∈ A, t.cost z ≤ Dispatch.fixed K b + 8 + b^2/2)
    (skip : ∀ z ∈ t.leaves, z ∉ A → t.cost z ≤ Dispatch.fixed K b + 4) : t.Pays b := by
  have hits : 15 ≤ 128*t.mass := by linarith only [small,portion,leakage sub]
  have h := Dispatch.Job.fixed_share hk (by omega : 236*69 ≤ K) hb
  have low := CM.two_sq_lt_three_V (by omega : 2048 ≤ b)
  have up := CM.V_le_U b
  have hi : 131072 ≤ b^2 := by nlinarith
  have room : 16*(8*Dispatch.fixed K b+36+b^2/2) < 15*CM.U b := by omega
  have cost := trial_bound sub selected skip
  have eq : A.sum weight = 1/8 := by linarith only [portion]
  rw [eq] at cost
  have lim : 16*(8*(Dispatch.fixed K b:ℚ)+36+((b^2/2:ℕ):ℚ)) < 15*CM.U b := by
    exact_mod_cast room
  unfold Tree.Pays
  linarith only [cost,lim,mul_le_mul_of_nonneg_right hits (Nat.cast_nonneg (α := ℚ) (CM.U b))]

end BitRace.Octant

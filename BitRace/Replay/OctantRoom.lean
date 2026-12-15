import BitRace.Replay.OctantLate

/-! 精确的选中失败余量和两组显式常数。成功限额不再约束选中后的失败。
    原前端、三位门及全部选择字都保持不变。 -/

namespace BitRace.Octant.Delayed
open Replay Finset
variable {b H s k : ℕ} {t : Tree} {A : Finset Bits}


theorem low (hb : 131072 ≤ b) : 2*b^2 < 3*CM.U b ∧ 131072*b ≤ b^2 := by
  refine ⟨(CM.two_sq_lt_three_V (by omega : 2048 ≤ b)).trans_le
    (Nat.mul_le_mul_left _ (CM.V_le_U b)),?_⟩
  rw [sq]
  exact Nat.mul_le_mul_right _ hb

theorem constant (hb : 131072 ≤ b) (h : 103*H ≤ b^2) :
    Window b H 128 (27*b^2/50) := by
  obtain ⟨u,v⟩ := low hb
  unfold Window
  omega

theorem rare (hb : 131072 ≤ b) (h : 103*H ≤ b^2) :
    Window b H (2*b) (53*b^2/90) := by
  obtain ⟨u,v⟩ := low hb
  refine ⟨by omega,by omega,?_⟩
  have le : 7*(H+4)+(H+8+53*b^2/90)+8*b ≤ CM.U b := by omega
  have mul := Nat.mul_le_mul_left (2*b) le
  rw [mul_add _ _ (8*b),show 2*b*(8*b)=16*b^2 by ring] at mul
  have := CM.U_le_square (by omega : 65 ≤ b)
  omega

theorem cap (hb : 131072 ≤ b) (h : 103*H ≤ b^2) (hs : s ≤ 53*b^2/90) :
    H+s+9 ≤ CM.V b := by
  have hv := CM.two_sq_lt_three_V (by omega : 2048 ≤ b)
  have := (low hb).2
  omega

theorem all (hb : 131072 ≤ b) {c : ℕ} (hc : c≤b) :
    CM.V b+c+WordScan.width b ≤ CM.U b := by
  have := (CM.gap_bounds (by omega : 65 ≤ b)).1
  rw [CM.U_eq_V_add_gap,WordScan.width]
  omega

end BitRace.Octant.Delayed

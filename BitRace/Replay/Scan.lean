import BitRace.Replay.Gap

/-! Numerical obstructions for the exact ranges used in the single-modulus
algorithm. This file has no dependency on either of the two identically
named UniformPair implementations. -/

namespace BitRace.Replay

/-- Even eliminating the trial loop completely would leave too many shifts
if every shift still needs a separate step. -/
theorem single_ranges {b r : ℕ} (hb : 65 ≤ b) (hr : b^2 + 1 ≤ r) :
    b^2 ≤ r - 1 ∧ b^2 - 1 ≤ b * r.sqrt - 1 ∧
    CM.U b < r - 1 ∧ CM.U b < b * r.sqrt - 1 ∧
    CM.V b < r - 1 ∧ CM.V b < b * r.sqrt - 1 := by
  have root : b ≤ r.sqrt := Nat.le_sqrt'.mpr (by omega)
  have prod := Nat.mul_le_mul_left b root
  have hu := CM.U_lt_mul_pred hb
  have hv := CM.V_lt_U hb
  rw [Nat.mul_sub, Nat.mul_one] at hu
  rw [sq] at hr ⊢
  omega

/-- If a traversal still pays one step per visited row, it must skip at
least this many rows to meet F's strict cost threshold on a cheap leaf. -/
theorem skipped_rows {b r visits : ℕ} (hb : 65 ≤ b) (hr : b^2 + 1 ≤ r)
    (cheap : visits < CM.U b) :
    b^2 ≤ 3 * (b * r.sqrt - 1 - visits) + 24 * b := by
  have rows := (single_ranges hb hr).2.1
  have := CM.U_upper b
  omega

end BitRace.Replay

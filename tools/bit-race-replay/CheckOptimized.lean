import BitRace.Replay.Scan
import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Bounds

/-! Run in a separate Lean process. The optimized and original implementations
both use UniformPair, so this check deliberately imports no legacy machine. -/
namespace ReplayOptimizedCheck

open BitRace UniformPair.Single

theorem optimized_ranges (n : ℕ) (h : 65 ≤ n.size) :
    CM.U n.size < select n - 1 ∧
    CM.U n.size < n.size * (select n).sqrt - 1 ∧
    CM.V n.size < select n - 1 ∧
    CM.V n.size < n.size * (select n).sqrt - 1 :=
  (Replay.single_ranges h (select_bounds n).1).2.2

/-- Counts, not extracted program running times. Even at one instruction
per row, a cheap success would have to avoid at least 1,386,230 rows. -/
theorem skip_2048 {n visits : ℕ} (hs : n.size = 2048) :
    (visits < CM.U n.size → 1386230 ≤ n.size * (select n).sqrt - 1 - visits) ∧
    (visits < CM.V n.size → 1390276 ≤ n.size * (select n).sqrt - 1 - visits) := by
  have lo := (Replay.single_ranges (b := n.size) (by omega) (select_bounds n).1).2.1
  rw [hs] at lo ⊢
  rw [CM.costs_2048.1, CM.costs_2048.2.1]
  norm_num at lo
  omega

#print axioms optimized_ranges
#print axioms skip_2048

end ReplayOptimizedCheck

import BitRace.Replay.Scan
import Conjectures.PrimeCertificates.UniformPairResearch.SingleCounts

namespace ReplayCountsCheck
open BitRace UniformPair.Single

theorem checks_lower (n : ℕ) (h : 65 ≤ n.size) :
    n.size ^ 2 - 1 ≤ checks n ∧ CM.U n.size < checks n ∧ CM.V n.size < checks n := by
  obtain ⟨_, lo, _, u, _, v⟩ := Replay.single_ranges h (select_bounds n).1
  exact ⟨lo, u, v⟩

#print axioms checks_lower

end ReplayCountsCheck

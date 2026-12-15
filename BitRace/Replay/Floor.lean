import BitRace.Replay.Coins
import BitRace.Replay.Reduction

/-! Necessary lower bounds on success probability, including failures,
input consumption, output, and the cost of selecting a rare leaf. -/
namespace BitRace.Replay

private theorem cost_floor (P : EF.Candidate) {b p k m : ℕ}
    (hf : EF.GenerateAt P.M b) (hp : p.Prime) (hs : p.size = b)
    (lower : ∀ z ∈ P.M.Z p,
      k * z.length + 1 + (if (P.M.out p z).1 then m else 0) ≤ P.M.g p z) :
    (k : ℚ) * meanBits (P.M.Z p) + 1 + (m : ℚ) * (P.M.ok p).sum weight <
      (CM.U b : ℚ) * (P.M.ok p).sum weight := by
  have win := (Integration.generatorBound_iff P.M b).mp ((EF.generateAt_iff P b).mp hf) p hp hs
  unfold Machines.G at win
  refine lt_of_le_of_lt ?_ ((div_lt_iff₀ (EF.success_pos P hp)).mp win)
  have mass := (P.generator p).1
  rw [← mass, Machines.ok, Finset.sum_filter, meanBits, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  have h := lower z hz
  cases e : (P.M.out p z).1 <;> simp only [e, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · have le : (k : ℚ) * z.length + 1 + 0 ≤ P.M.g p z := by exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_left le (EF.weight_pos z).le]
  · have le : (k : ℚ) * z.length + 1 + m ≤ P.M.g p z := by exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_left le (EF.weight_pos z).le]

/-- A necessary success rate for *any* pair satisfying F, irrespective of
certificate format. Equivalently (U−b)s > 3 with s the success probability. -/
theorem universal_mass_floor (P : EF.Candidate) {b p : ℕ}
    (hf : EF.GenerateAt P.M b) (hp : p.Prime) (hs : p.size = b) :
    3 < ((CM.U b : ℚ) - b) * (P.M.ok p).sum weight := by
  have lower (z : Bits) (hz : z ∈ P.M.Z p) :
      1 * z.length + 1 + (if (P.M.out p z).1 then b + 2 else 0) ≤ P.M.g p z := by
    split
    · rename_i ha
      have ok : z ∈ P.M.ok p := Finset.mem_filter.mpr ⟨hz, ha⟩
      have h := gen_success_lower P ok
      have pos : 0 < (P.M.out p z).2.length := ((P.generator p).2.2.2.2 z ok).1
      omega
    · have h := EF.generator_io_cost P.generator hz
      omega
  have h := cost_floor P hf hp hs lower
  push_cast at h
  linarith only [h, mean_ge_success P hp]

/-- Replay pays for reading AND printing choices, even on failures.
For the same s it needs (U−b+3)s > 5. -/
theorem replay_work_floor {S : Type} [Fintype S] (P : Plan S) (valid : Valid P.tree)
    {b p : ℕ} (hf : GenerateAll P.tree b) (hp : p.Prime) (hs : p.size = b) :
    2 * meanBits (P.tree p).leaves + 1 + ((b : ℚ) + 1) * (P.tree p).mass <
      (CM.U b : ℚ) * (P.tree p).mass ∧
    5 < ((CM.U b : ℚ) - b + 3) * (P.tree p).mass := by
  obtain ⟨k, e, h0⟩ := addresses P.start
  let C := P.candidate e h0 valid
  have fast := (P.generator_iff e h0 valid b).mpr hf
  have lower (z : Bits) (hz : z ∈ C.M.Z p) :
      2 * z.length + 1 + (if (C.M.out p z).1 then b + 1 else 0) ≤ C.M.g p z := by
    change z ∈ (P.tree p).leaves at hz
    change 2 * z.length + 1 + (if (P.tree p).accept z then b + 1 else 0) ≤ (P.tree p).cost z
    split
    · rename_i ha
      have h := success_cost P valid ha
      omega
    · have h := Tree.leaf_length hz
      unfold Tree.cost
      omega
  have h := cost_floor C fast hp hs lower
  push_cast at h
  refine ⟨h, ?_⟩
  change 5 < ((CM.U b : ℚ) - b + 3) * (C.M.ok p).sum weight
  linarith only [h, mean_ge_success C hp]

end BitRace.Replay

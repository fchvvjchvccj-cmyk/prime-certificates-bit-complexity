import BitRace.Speed
import BitRace.Replay.Retry

/-! Connect the exact costs of a replay plan to both jobs on one candidate. -/
namespace BitRace.Replay

/-- On a prefix of a complete word, the verifier visits every supplied bit.
In particular a long failing leaf cannot hide behind the length budget. -/
theorem Tree.take_time {t : Tree} {z : Bits} (hz : z ∈ t.leaves) (m : ℕ) :
    (z.take m).length < t.time (z.take m) := by
  induction t generalizing z m with
  | halt =>
    simp [leaves] at hz
    subst z
    simp [time]
  | tick _ ih => exact Nat.lt_succ_of_lt (ih hz m)
  | fork l r ihl ihr =>
    cases m with
    | zero => simp [time]
    | succ m =>
      cases z with
      | nil => exact (nil_not_mem _ _ hz).elim
      | cons d z =>
        cases d
        · exact Nat.succ_lt_succ (ihl (left_mem.mp hz) m)
        · exact Nat.succ_lt_succ (ihr (right_mem.mp hz) m)

def VerifyAll (T : ℕ → Tree) (b : ℕ) : Prop :=
  ∀ n : ℕ, n.size = b → ∀ z ∈ (T n).leaves, (T n).time z + 1 < CM.V b

def GenerateAll (T : ℕ → Tree) (b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p.size = b → (T p).Pays b

namespace Plan

variable {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
  (entry : e (active P.start) = 0) (valid : Valid P.tree)

/-- E is equivalent to the complete-leaf condition. A truncated prefix
of length budget b would itself violate E if any longer leaf existed. -/
theorem verifier_iff {b : ℕ} (hb : 65 ≤ b) :
    EF.VerifyAt (P.candidate e entry valid).M b ↔ VerifyAll P.tree b := by
  rw [EF.verifyAt_iff, Integration.verifierBound_iff]
  change (∀ n c, Nat.size n = b → List.length c ≤ budget b →
    (P.tree n).time c + 1 < CM.V b) ↔ _
  constructor
  · intro h n hs z hz
    have ht := h n (z.take (budget b)) hs (by simp)
    have hl := Tree.take_time hz (budget b)
    rw [List.length_take] at hl
    have hcap : CM.V b ≤ budget b := by
      apply ((CM.V_le_U b).trans (CM.U_le_square hb)).trans
      unfold budget
      nlinarith
    exact h n z hs (by omega)
  · intro h n c hs _
    obtain ⟨z, hz, ht⟩ := (P.tree n).dominated c
    exact lt_of_le_of_lt (Nat.succ_le_succ ht) (h n hs z hz)

/-- F is exactly the weighted inequality for the same tree. -/
theorem generator_iff (b : ℕ) :
    EF.GenerateAt (P.candidate e entry valid).M b ↔ GenerateAll P.tree b := by
  rw [EF.generateAt_iff, Integration.generatorBound_iff]
  constructor
  · intro h p hp hs
    exact (div_lt_iff₀ (EF.success_pos (P.candidate e entry valid) hp)).mp (h p hp hs)
  · intro h p hp hs
    exact (div_lt_iff₀ (EF.success_pos (P.candidate e entry valid) hp)).mpr (h p hp hs)

theorem target_iff {b₀ : ℕ} (hb : 65 ≤ b₀) :
    MeetsTarget (P.candidate e entry valid).M b₀ ↔
      ∀ b ≥ b₀, VerifyAll P.tree b ∧ GenerateAll P.tree b := by
  let C := P.candidate e entry valid
  rw [Integration.target_iff_speed hb C.generator C.verifier]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro h
  rw [← EF.generateAt_iff C, ← EF.verifyAt_iff C, and_comm]
  exact and_congr (P.verifier_iff e entry valid (hb.trans h)) (P.generator_iff e entry valid b)

end Plan

/-- Once the finite core is fixed, the teams may choose different thresholds.
All certificates, including malformed strings, have already been accounted for. -/
theorem frozen_of_replay {S : Type} [Fintype S] (P : Plan S) (valid : Valid P.tree)
    {E F : ℕ} (he : ∀ b ≥ E, VerifyAll P.tree b) (hf : ∀ b ≥ F, GenerateAll P.tree b) :
    D3.Frozen := by
  obtain ⟨k, e, h0⟩ := addresses P.start
  let C := P.candidate e h0 valid
  apply EF.frozen_of_jobs (P := C)
  · exact ⟨max E 65, fun b hb => (P.verifier_iff e h0 valid (by omega)).mpr
      (he b (by omega))⟩
  · exact ⟨F, fun b hb => (P.generator_iff e h0 valid b).mpr (hf b hb)⟩

end BitRace.Replay

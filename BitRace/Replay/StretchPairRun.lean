import BitRace.Replay.StretchPairLoad

/-! Distinguish a conclusive rejection from a miss. On either exit
the caller sees its original frame and the result, never a guessed factor. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Pair
open Replay

variable {S T : Type} {K u m J n x : ℕ}
  {A : Adapter Slot K u m} {B : Batch K m u S T} {j : Slot}
  {w a b : Bits} {tree : Tree} {P : S → Cmd S}

def rejectBit (K J n x : ℕ) (j : Slot) :=
  if ready (build (load K) beginState J n x).1 then
    vote n (spike (first K J n)) (spike (second K J n)) j else false

theorem rejects_iff : rejectBit K J n x j = true ↔
    0 < extract K J n ∧ n ∣ first K J n * second K J n := by
  rw [rejectBit,← live (x:=x)]
  split
  · rename_i hit
    rw [spike_criterion,and_iff_right hit]
  · rename_i miss
    simp only [miss,false_and,Bool.false_eq_true]

theorem sound (big : 152 < 2^K) (hit : rejectBit K J n x j = true) : ¬ n.Prime := by
  have yes := rejects_iff.mp hit
  exact reject big yes.1 yes.2

theorem survives (big : 152 < 2^K) (prime : n.Prime) (J x : ℕ) (j : Slot) :
    rejectBit K J n x j = false := by
  cases e : rejectBit K J n x j
  · rfl
  · exact False.elim (sound big e prime)

theorem pair_trace (exec : Executes A B j) (go : Bool → S)
    (hk : 0 < K) (big : 152 < 2^K) (odd : Odd n)
    (width : J = (n.size+K+1)/K) (hx : x < 2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    (r : Runs P (go (rejectBit K J n x j)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (controller A (load K) B ready (fun _ => go) P)
      (.inl (.entry (true,none,beginState))) w (stack (Trim.frame A.raw J n x) a) b
      (timed (charge u m J (ready (build (load K) beginState J n x).1)) tree) := by
  have pos := (stream_time J n hk odd.pos width).1
  refine filter_trace exec (load K) beginState ready (fun _ => go) hk big odd width hx src
    (spike (first K J n)) (spike (second K J n)) (generated big pos _ _) ?_ r
  intro hit i
  obtain ⟨_,l,_,r⟩ := interior big (live.mp hit)
  exact ⟨(spike_le _ i).trans l.le,(spike_le _ i).trans r.le⟩

end BitRace.PowerClass.Stretch.Nineteen.Pair

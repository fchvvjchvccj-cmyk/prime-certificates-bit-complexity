import BitRace.Replay.StretchFilter
import BitRace.Replay.StretchWitness

/-! Route the bounded state machine using the result of the actual scan.
A negative result does not exclude a prime; it leaves the caller undecided. -/
namespace BitRace.PowerClass.Stretch.Nineteen
open Replay

variable {S T : Type} {K u m J n x : ℕ}
  {A : Adapter Slot K u m} {B : Batch K m u S T} {j : Slot}
  {w a b : Bits} {tree : Tree} {P : S → Cmd S}

def reported (K J n x : ℕ) (j : Slot) :=
  if activate (build (feeder K) beginState J n x).1 then
    vote n (left (extract K J n)) (right (extract K J n)) j else false

theorem reports_iff (fit : n < (2^K)^J) :
    reported K J n x j = true ↔
      (0 < extract K J n ∧ n%19=4) ∧ n ∣ norm (extract K J n) := by
  rw [reported,← active_iff (x:=x) fit]
  split
  · rename_i hit
    rw [vote,decide_eq_true_eq,criterion,and_iff_right hit]
  · rename_i miss
    simp only [miss,false_and,Bool.false_eq_true]

theorem reported_orbit (fit : n < (2^K)^J) (odd : Odd n)
    (hit : reported K J n x j = true) :
    1 < 19 ∧ n.Coprime 19 ∧ ∀ p : ℕ, p.Prime → p ∣ n →
      ∃ i < orderOf (n : ZMod 19), p ≡ n^i [MOD 19] := by
  obtain ⟨⟨_,res⟩,ok⟩ := (reports_iff fit).mp hit
  exact orbit (t:=root (extract K J n)) res odd ok

theorem norm_trace (exec : Executes A B j) (go : Control → Bool → S)
    (hk : 0 < K) (big : 152 < 2^K)
    (odd : Odd n) (width : J = (n.size+K+1)/K) (hx : x < 2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    (r : Runs P (go (build (feeder K) beginState J n x).1 (reported K J n x j)) w
      (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (controller A (feeder K) B activate go P) (.inl (.entry (true,none,beginState))) w
      (stack (Trim.frame A.raw J n x) a) b
      (timed (charge u m J (activate (build (feeder K) beginState J n x).1)) tree) := by
  obtain ⟨pos,fit⟩ := stream_time J n hk odd.pos width
  refine filter_trace exec (feeder K) beginState activate go hk big odd width hx src
    (left (extract K J n)) (right (extract K J n)) (factors big pos _ _) ?_ r
  intro hit i
  have large := ((active_iff fit).mp hit).1
  have bound := extract_bound K J n
  exact vectors_fit (by omega) i

end BitRace.PowerClass.Stretch.Nineteen

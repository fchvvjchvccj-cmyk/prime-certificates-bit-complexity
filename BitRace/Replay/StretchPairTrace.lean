import BitRace.Replay.StretchPairMux

/-! The low-block choice and its two continuations are part of one fixed
controller. Only the selected vector pair gets loaded and compared. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Mux
open Replay

variable {K J n x u m : ℕ} {S T : Type}
  {A : Adapter Slot K u m} {B : Batch K m u S T} {j : Slot}
  {w a b : Bits} {tree : Tree} {P : S → Cmd S}

def ticks (u m K J n x : ℕ) := charge u m J (ready (build (load K) initial J n x).1)

def drive (A : Adapter Slot K u m) (B : Batch K m u S T)
    (go : Result → S) (P : S → Cmd S) : Whole State S T K m u → Cmd (Whole State S T K m u) :=
  controller A (load K) B ready (fun q v => go (send q v)) P

theorem mux_trace (exec : Executes A B j) (go : Result → S)
    (hk : 0 < K) (big : 152 < 2^K) (odd : Odd n)
    (width : J = (n.size+K+1)/K) (hx : x < 2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    (r : Runs P (go (inspect K J n x j)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (drive A B go P) (.inl (.entry (true,none,initial))) w
      (stack (Trim.frame A.raw J n x) a) b (timed (ticks u m K J n x) tree) := by
  obtain ⟨pos,fit⟩ := stream_time J n hk odd.pos width
  have splitAt := resolved pos K n x
  cases choice : which K n with
  | false =>
    rw [choice] at splitAt
    refine filter_trace exec (load K) initial ready (fun q v => go (send q v))
      hk big odd width hx src (left (extract K J n)) (right (extract K J n)) ?_ ?_ ?_
    · rw [splitAt]
      exact factors big pos _ _
    · rw [splitAt]
      intro hit i
      have yes : activate (build (feeder K) beginState J n x).1 = true := hit
      have live := ((active_iff fit).mp yes).1
      have bound := extract_bound K J n
      exact vectors_fit (by omega) i
    · rw [splitAt]
      rw [inspect,choice] at r
      exact r
  | true =>
    rw [choice] at splitAt
    refine filter_trace exec (load K) initial ready (fun q v => go (send q v))
      hk big odd width hx src (Pair.spike (Pair.first K J n))
      (Pair.spike (Pair.second K J n)) ?_ ?_ ?_
    · rw [splitAt]
      exact Pair.generated big pos _ _
    · rw [splitAt]
      intro hit i
      have yes : Pair.ready (build (Pair.load K) beginState J n x).1 = true := hit
      obtain ⟨_,l,_,r⟩ := Pair.interior big (Pair.live.mp yes)
      exact ⟨(Pair.spike_le _ i).trans l.le,(Pair.spike_le _ i).trans r.le⟩
    · rw [splitAt]
      rw [inspect,choice] at r
      exact r

theorem ticks_le (K J n x : ℕ) :
    ticks (5*K+1) (19*(3*K+1)+K+2) K J n x ≤ nineteen K J :=
  charge_le _ _ _ _

theorem six_with_fuel {b : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ b) (width : J=(b+K+1)/K)
    (fuel : ℕ) (left : fuel ≤ 5*nineteen K J + (3*b^2)/200) :
    ticks (5*K+1) (19*(3*K+1)+K+2) K J n x + fuel ≤ 16*b^2/25 := by
  have z := six_and_reserve hk hb
  rw [← width] at z
  have th := ticks_le K J n x
  omega

end BitRace.PowerClass.Stretch.Nineteen.Mux

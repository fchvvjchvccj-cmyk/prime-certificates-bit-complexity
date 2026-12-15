import BitRace.Replay.StretchPairDecision
import BitRace.Replay.StretchPairTrace

/-! A conclusive hit halts false, without requiring a trace for an unreachable
continuation. The other two outcomes resume the caller with or without
an additional restriction. The unchanged frame includes the original sample. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Mux
open Replay

variable {K J n x u m : ℕ} {S T : Type}
  {A : Adapter Slot K u m} {B : Batch K m u (Unit ⊕ S) T} {j : Slot}
  {w a b : Bits} {tree : Tree} {P : S → Cmd S}

def next (go : Bool → S) : Result → Unit ⊕ S
  | .reject => .inl ()
  | .restricted => .inr (go true)
  | .miss => .inr (go false)

def tail (P : S → Cmd S) : Unit ⊕ S → Cmd (Unit ⊕ S) :=
  merge (fun _ => .halt false) P

def stage (A : Adapter Slot K u m) (B : Batch K m u (Unit ⊕ S) T)
    (go : Bool → S) (P : S → Cmd S) := drive A B (next go) (tail P)

def after (v : Result) (tree : Tree) :=
  if v = .reject then Tree.halt false else tree

def hasOrbit (v : Result) : Bool := decide (v = .restricted)

theorem exit_trace (exec : Executes A B j) (go : Bool → S)
    (hk : 0 < K) (big : 152 < 2^K) (odd : Odd n)
    (width : J = (n.size+K+1)/K) (hx : x < 2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    (r : inspect K J n x j ≠ .reject →
      Runs P (go (hasOrbit (inspect K J n x j))) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (stage A B go P) (.inl (.entry (true,none,initial))) w
      (stack (Trim.frame A.raw J n x) a) b
      (timed (ticks u m K J n x) (after (inspect K J n x j) tree)) := by
  refine mux_trace exec (next go) hk big odd width hx src ?_
  cases h : inspect K J n x j with
  | reject => exact .halt rfl
  | restricted =>
    rw [h] at r
    exact relocate (L:=tail P) Sum.inr (fun _ => rfl) (r (by decide))
  | miss =>
    rw [h] at r
    exact relocate (L:=tail P) Sum.inr (fun _ => rfl) (r (by decide))

theorem stops (exec : Executes A B j) (go : Bool → S) (P : S → Cmd S)
    (hk : 0 < K) (big : 152 < 2^K) (odd : Odd n)
    (width : J = (n.size+K+1)/K) (hx : x < 2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x)) (hit : inspect K J n x j = .reject) :
    ¬ n.Prime ∧ Runs (stage A B go P) (.inl (.entry (true,none,initial))) w
      (stack (Trim.frame A.raw J n x) a) b (timed (ticks u m K J n x) (.halt false)) := by
  refine ⟨reject_safe big hit,?_⟩
  refine mux_trace exec (next go) hk big odd width hx src ?_
  rw [hit]
  exact .halt rfl

theorem catches_family (exec : Executes A B j) (go : Bool → S) (P : S → Cmd S)
    (hk : 0 < K) (big : 5776 < 2^K) (odd : Odd n)
    (width : J = (n.size+K+1)/K) (hx : x < 2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    {t : ℕ} (degree : ℕ) (bound : t ≤ 75)
    (shape : n = Pair.member ((2^K)^(degree+1)) t) :
    ¬ n.Prime ∧ Runs (stage A B go P) (.inl (.entry (true,none,initial))) w
      (stack (Trim.frame A.raw J n x) a) b (timed (ticks u m K J n x) (.halt false)) := by
  apply stops exec go P hk (by omega) odd width hx src
  have fit := (stream_time J n hk odd.pos width).2
  rw [shape] at fit ⊢
  exact picks_pair big degree bound fit x j

end BitRace.PowerClass.Stretch.Nineteen.Mux

import BitRace.Replay.Dispatch

/-! A continuation only has to run on the large odd inputs and words
which reach the other exit of the guard. No hypotheses on small or even
inputs are imposed. -/
namespace BitRace.Dispatch

open Replay EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep
open Marked.MontGuard

variable {K M : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

def into (K : ℕ) : Cmd S → Cmd (Board K ⊕ Option S)
  | .halt v => .halt v
  | .read j => .read (fun o => .inr (some (j o)))
  | .toss j => .toss (fun v => .inr (some (j v)))
  | .putA v q => .putA v (.inr (some q))
  | .putB v q => .putB v (.inr (some q))
  | .getA j => .getA (fun o => .inr (some (j o)))
  | .getB j => .getB (fun o => .inr (some (j o)))

def branch (q : S) (stop : Bool) := if stop then none else some q

def after (K : ℕ) (L : S → Cmd S) : Option S → Cmd (Board K ⊕ Option S)
  | none => .halt false
  | some p => into K (L p)

def reached (K M n : ℕ) (z : Bits) : Prop :=
  M ≤ n.size ∧ Odd n ∧ z.length = WordScan.width n.size ∧ Frame.reject K n (Marked.base z) = false

structure Job (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) (M : ℕ) (S : Type) where
  L : S → Cmd S
  q : S
  yes : ℕ → Bits → Bool
  steps : ℕ → Bits → ℕ
  run : ∀ n z, reached K M n z → Runs L q []
    (stack (Frame.ready e d (limbs n.size K) n (Marked.base z)) []) []
    (TwoTests.ticks (steps n z) (yes n z))

namespace Job
variable (J : Job e d M S)

def guardCode := Marked.MontGuard.table e d (branch J.q) (after K J.L)
def packed := Frame.table e d J.guardCode (beginAt K 0)
def startPC (K : ℕ) : Frame.Board K ⊕ (Board K ⊕ Option S) := Frame.reader .sep

theorem resume {s : S} {u a b : Bits} {t : Tree} (h : Runs J.L s u a b t) :
    Runs J.guardCode (.inr (some s)) u a b t := by
  have aux (s : S) : J.guardCode (.inr (some s)) = into K (J.L s) := rfl
  induction h with
  | halt h => exact .halt (by rw [aux,h];rfl)
  | read h _ ih => exact .read (by rw [aux,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [aux,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [aux,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [aux,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [aux,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [aux,h];rfl) ih

def acceptLarge (n : ℕ) (z : Bits) :=
  if Frame.reject K n (Marked.base z) then false else J.yes n z

def charged (n : ℕ) (z : Bits) :=
  if Frame.reject K n (Marked.base z) then 0 else J.steps n z

def preCost (K n : ℕ) (z : Bits) :=
  Frame.cost K n (Marked.base z) + total K (limbs n.size K)

theorem at_gate {n : ℕ} {z : Bits} (big : M ≤ n.size) (ho : Odd n)
    (len : z.length = WordScan.width n.size) :
    Runs J.guardCode (.inr (branch J.q (Frame.reject K n (Marked.base z)))) []
      (stack (Frame.ready e d (limbs n.size K) n (Marked.base z)) []) []
      (TwoTests.ticks (J.charged n z) (J.acceptLarge n z)) := by
  unfold charged acceptLarge branch
  split
  · exact .halt rfl
  next no =>
    exact J.resume (J.run n z ⟨big,ho,len,Bool.eq_false_iff.mpr no⟩)

theorem packed_run (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    {n : ℕ} {z : Bits} (big : M ≤ n.size) (ho : Odd n)
    (len : z.length = WordScan.width n.size) :
    Runs J.packed (startPC K) [] n.bits.reverse (Marked.base z).bits.reverse
      (TwoTests.ticks (preCost K n z + J.charged n z) (J.acceptLarge n z)) := by
  have hx := (Frame.raw_base (n := n) (by omega) len).2
  have h := (Frame.through hk (hm.trans big) ho hx (J.at_gate big ho len)).1
  rw [Frame.timed_ticks] at h
  exact h

def answer (n : ℕ) (z : Bits) :=
  if n.size < M then decide n.Prime
  else if Odd n then J.acceptLarge n z else false

def work (n : ℕ) (z : Bits) :=
  if n.size < M then 3*n.size+2
  else if Odd n then 6*n.size+3+(preCost K n z+J.charged n z)
  else 3*n.size+2

abbrev Addr (K M : ℕ) (S : Type) :=
  Dispatch.PC M ⊕ (Frame.Board K ⊕ (Board K ⊕ Option S))

theorem halt_ticks (v : Bool) : Tree.halt v = TwoTests.ticks 0 v := rfl

def core (hk : 16384 ≤ K) (hm : 8*K ≤ M) : Marked.Core (Addr K M S) where
  K := Dispatch.table M J.packed (startPC K)
  q := .inl .boot
  yes := J.answer
  work := J.work
  run n z len := by
    unfold answer work
    by_cases tiny : n.size < M
    · rw [ite_eq_left tiny,ite_eq_left tiny]
      have h := Dispatch.small J.packed (startPC K) tiny
        (x := []) (b := (Marked.base z).bits.reverse)
      simpa only [halt_ticks, Frame.timed_ticks, add_zero] using h
    rw [ite_eq_right tiny,ite_eq_right tiny]
    by_cases ho : Odd n
    · rw [ite_eq_left ho,ite_eq_left ho]
      have h := Dispatch.live J.packed (startPC K) (le_of_not_gt tiny) ho
        (J.packed_run hk hm (le_of_not_gt tiny) ho len)
      rw [Frame.timed_ticks] at h
      exact h
    rw [ite_eq_right ho,ite_eq_right ho]
    have h := Dispatch.even J.packed (startPC K) (le_of_not_gt tiny) ho
      (x := []) (b := (Marked.base z).bits.reverse)
    simpa only [halt_ticks, Frame.timed_ticks, add_zero] using h

end Job
end BitRace.Dispatch

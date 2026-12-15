import BitRace.Replay.StretchTailRun

/-! A bounded control word is pushed onto the initially arbitrary B
suffix, then consumed in the same computation as the partial-order
test. No guessed certificate or external advice at the callback. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Probe
open Wheel Replay
variable {S I : Type} {K W J n x m : ℕ}
    {A : Adapter I K (5*K+1) m} {e : Wire K} {C : S → Cmd S}
    {go : Bool × Bool → S} {w a b : Bits} {tree : Tree}

inductive PC (K W : ℕ) where
  | push (u : Buffer W)
  | read (p : Slide.PC (Seek.State K) (5*K+1))
  | seed (x : Block K) (p : Dual.PC K)
  | eval (x : Block K) (p : Pulse.Addr K)
  | back (p : Tail.PC K)

noncomputable section
local instance (q : ℕ) : Fintype (Buffer q) := (List.finite_length_le Bool q).fintype
deriving instance Fintype for PC
end

def emit (K W : ℕ) (xs : Bits) : PC K W :=
  if xs=[] then .read (.start (Seek.fresh K))
  else .push (BitRace.PowerClass.Stretch.bound W xs)

def code (A : Adapter I K (5*K+1) m) (e : Wire K) (f : PC K W → S) (go : Bool × Bool → S) :
    PC K W → Cmd S
  | .push u => .putB (u.val.head?.getD false) (f (emit K W u.val.tail))
  | .read p => Slide.code (Seek.enter A e) (f ∘ PC.read)
      (fun q => f (.seed q.saved (Dual.main K))) p
  | .seed x p => Dual.code e (f ∘ PC.seed x) (f (.eval x (.driver .call))) p
  | .eval x p => Pulse.core e (f ∘ PC.eval x) (f (.back (.load x (.start first)))) p
  | .back p => Tail.code A e (f ∘ PC.back) go p

def Linked (L : S → Cmd S) (A : Adapter I K (5*K+1) m)
    (e : Wire K) (f : PC K W → S) (go : Bool × Bool → S) :=
  ∀ s, L (f s)=code A e f go s

variable {f : PC K W → S}

theorem write (h : Linked C A e f go) (xs : Bits) (small : xs.length≤W)
    (r : Runs C (f (.read (.start (Seek.fresh K)))) w a (xs.reverse ++ b) tree) :
    Runs C (f (emit K W xs)) w a b (timed xs.length tree) := by
  induction xs generalizing b with
  | nil => exact r
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    have u := ih (by rw [List.length_cons] at small;omega) (b:=x::b) r
    rw [emit,ite_eq_right (List.cons_ne_nil _ _),List.length_cons,timed_succ]
    exact .putB (by rw [h,code,value small];rfl) u

end BitRace.PowerClass.Stretch.Sparse.Descend.Probe

import BitRace.Replay.StretchCheap

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Fast
open Wheel Replay

variable {K J n x m : ℕ} {I S : Type} {A : Adapter I K (5*K+1) m}
    {e : Wire K} {C : S → Cmd S} {go : Bool → S} {w a b : Bits} {tree : Tree}

inductive PC (K : ℕ) where
  | count (p : Fork.Address K (codeWidth K))
  | localKey (r : ZMod 11) (p : Probe.PC K 15)
  | wide (p : Seek.Address K 15)

noncomputable section
deriving instance Fintype for PC
end

def begin (K : ℕ) : PC K := .count (.start (0,1))

def consult (K : ℕ) (r : ZMod 11) : PC K :=
  .localKey r (Probe.emit K 15 (word Fork.small.reverse).reverse)

def next (f : PC K → S) (go : Bool → S) (r : ZMod 11) (p : Bool × Bool) : S :=
  if need r p then f (.wide (Fork.launch K 15 Fork.large)) else go p.2

def route (f : PC K → S) (go : Bool → S) (r : ZMod (codeWidth K)) : S :=
  if late r then f (consult K (factor r)) else go (smallDiv r)

def code (A : Adapter I K (5*K+1) m) (e : Wire K) (f : PC K → S)
    (go : Bool → S) : PC K → Cmd S
  | .count p => Slide.code (Fork.remainder A (codeWidth K)) (f ∘ PC.count)
      (route f go ∘ Prod.fst) p
  | .localKey r p => Probe.code A e (f ∘ PC.localKey r) (next f go r) p
  | .wide p => Seek.code A e (f ∘ PC.wide) go p

def Linked (C : S → Cmd S) (A : Adapter I K (5*K+1) m) (e : Wire K)
    (f : PC K → S) (go : Bool → S) := ∀ t, C (f t)=code A e f go t

variable {f : PC K → S}

theorem wide_run [NeZero n] (h : Linked C A e f go) (hk : 8≤K)
    (odd : Odd n) (pos : 1<n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (stored : x<2^K) (src : Source A.pro J n x (Trim.frame A.raw J n x))
    (r : ZMod 11) (v : Bool × Bool)
    (out : Runs C (go (grade r v (widebit K J n))) w
      (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs C (next f go r v) w (stack (Trim.frame A.raw J n x) a) b
      (timed (afterSmall K J r v) tree) := by
  rw [stopping] at out
  unfold next afterSmall
  by_cases z : need r v=true
  · rw [ite_eq_left z,ite_eq_left z]
    rw [ite_eq_left z] at out
    have link : Seek.Linked C A e (f ∘ PC.wide) go := fun p => h (.wide p)
    exact Seek.engine link (by omega) odd pos room size stored src Fork.large
      Fork.payload.2.2.2.2.1 out
  · rw [ite_eq_right z,ite_eq_right z]
    rw [ite_eq_right z] at out
    exact out

end BitRace.PowerClass.Stretch.Sparse.Descend.Fast

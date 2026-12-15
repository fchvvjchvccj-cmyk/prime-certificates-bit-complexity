import BitRace.Replay.Core
import Mathlib.Logic.Function.Iterate

/-!
Linear-width transfer for the recovery frame. A counts processed rows in unary, using
only one bit per row, rather than scanning the wide accumulator for each insertion.
Width changes are charged on the bit machine, including both sentinels and every tag.
-/

namespace BitRace.PowerClass.Stretch
open Replay

/-- Local bit-format definitions keep this kernel independent of the large
conversion and arithmetic families. The adapter proves equality with Sweep.stack. -/
abbrev Column (m : ℕ) := {w : Bits // w.length = m}
abbrev Buffer (m : ℕ) := {w : Bits // w.length ≤ m}

def stack {m : ℕ} : List (Column m) → Bits → Bits
  | [], a => false :: a
  | c :: cs, a => true :: (c.val ++ stack cs a)

abbrev timed (t : ℕ) (tree : Tree) := Tree.tick^[t] tree

theorem timed_succ (t : ℕ) (tree : Tree) :
    timed (t+1) tree = .tick (timed t tree) := Function.iterate_succ_apply' _ _ _

theorem timed_add (t u : ℕ) (tree : Tree) :
    timed (t+u) tree = timed t (timed u tree) := Function.iterate_add_apply _ _ _ _

/-- A fixed finite low-to-high stream transformer, then a distinguished pad row.
The width and finite control are fixed. No argument here is the input length. -/
structure Map (Q : Type) (u m : ℕ) where
  step : Q → Column u → Q × Column m
  zero : Column m
  mark : Column m

/-- The input counter has one bit per consumed row. Its delimiter is distinct
from the row tags because it is removed before the next row is read. -/
inductive PC (Q : Type) (u m : ℕ) where
  | entry (q : Q)
  | initA (q : Q)
  | initB (q : Q)
  | scan (q : Q)
  | skid (q : Q)
  | tag (q : Q)
  | pull (q : Q) (pre : Buffer u)
  | seal (q : Q) (v : Column m)
  | undo (q : Q) (v : Column m)
  | back (q : Q) (v : Column m)
  | plus (q : Q) (v : Column m)
  | send (q : Q) (post : Buffer m)
  | last (q : Q)
  | pad (q : Q)
  | write (q : Q) (mode : Option Bool) (post : Buffer m)
  | copy (q : Q)
  | take (q : Q) (rem : Fin (m + 1))
  | give (q : Q) (rem : Fin (m + 1)) (bit : Bool)

variable {Q S : Type} {u m : ℕ}

def bound (k : ℕ) (l : Bits) : Buffer k :=
  if h : l.length ≤ k then ⟨l,h⟩ else ⟨[],Nat.zero_le _⟩

theorem value {k : ℕ} {l : Bits} (h : l.length ≤ k) : (bound k l).val = l := by
  rw [bound, dite_eq_left h]

def collect (f : Map Q u m) (q : Q) (pre : Bits) : PC Q u m :=
  if h : pre.length = u then
    let y := f.step q ⟨pre,h⟩
    .seal y.1 y.2
  else .pull q (bound u pre)

def sendA (q : Q) (mode : Option Bool) (c : Column m) : PC Q u m :=
  .write q mode (bound m c.val.reverse)

def after (f : Map Q u m) (q : Q) : Option Bool → PC Q u m
  | none => .pad q
  | some true => sendA q (some false) f.zero
  | some false => .copy q

def code (f : Map Q u m) (ι : PC Q u m → S) (go : Q → S) :
    PC Q u m → Cmd S
  | .entry q => .putB false (ι (.initA q))
  | .initA q => .putA true (ι (.initB q))
  | .initB q => .putB true (ι (.scan q))
  | .scan q => .getA (fun o => ι (if o.getD false then .tag q else .skid q))
  | .skid q => .putB false (ι (.scan q))
  | .tag q => .getA (fun o => ι (if o.getD false then collect f q [] else .last q))
  | .pull q xs => .getA (fun o => ι (collect f q (xs.val ++ [o.getD false])))
  | .seal q v => .putA true (ι (.undo q v))
  | .undo q v => .getB (fun o => ι (if o.getD false then .plus q v else .back q v))
  | .back q v => .putA false (ι (.undo q v))
  | .plus q v => .putA false (ι (.send q (bound m v.val)))
  | .send q xs => match xs.val with
      | [] => .putB true (ι (.initB q))
      | w :: ws => .putB w (ι (.send q (bound m ws)))
  | .last q => .putA false (ι (.pad q))
  | .pad q => .getB (fun o => ι (if o.getD false then sendA q (some true) f.mark
      else sendA q none f.zero))
  | .write q mode xs => match xs.val with
      | [] => .putA true (ι (after f q mode))
      | w :: ws => .putA w (ι (.write q mode (bound m ws)))
  | .copy q => .getB (fun o => if o.getD false then ι (.take q ⟨m,Nat.lt_succ_self m⟩) else go q)
  | .take q k => if k.val = 0 then .putA true (ι (.copy q))
      else .getB (fun o => ι (.give q ⟨k.val - 1, Nat.lt_of_le_of_lt
        (Nat.sub_le _ _) k.isLt⟩ (o.getD false)))
  | .give q k w => .putA w (ι (.take q k))

def Linked (P : S → Cmd S) (f : Map Q u m) (ι : PC Q u m → S) (go : Q → S) :=
  ∀ p, P (ι p) = code f ι go p

def fuel : ℕ → Bits → Bits
  | 0, a => a
  | i+1, a => false :: fuel i a

def rev (v : Column m) : Column m := ⟨v.val.reverse, by rw [List.length_reverse,v.property]⟩

theorem rev_rev (v : Column m) : rev (rev v) = v := Subtype.ext (List.reverse_reverse _)

def recover : List (Column m) → List (Column m)
  | [] => []
  | v :: vs => recover vs ++ [rev v]

def padding (f : Map Q u m) (i : ℕ) := f.zero :: f.mark :: List.replicate i f.zero

def expand (f : Map Q u m) (q : Q) : List (Column u) → Q × List (Column m)
  | [] => (q,[])
  | c :: cs =>
    let v := f.step q c
    let y := expand f v.1 cs
    (y.1, v.2 :: y.2)

theorem expand_length (f : Map Q u m) (q : Q) (cs : List (Column u)) :
    (expand f q cs).2.length = cs.length := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih => simp only [expand,List.length_cons,ih]

theorem stack_cons (v : Column m) (vs : List (Column m)) (a : Bits) :
    stack (v::vs) a = true :: (v.val ++ stack vs a) := rfl

end BitRace.PowerClass.Stretch

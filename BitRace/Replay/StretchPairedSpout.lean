import BitRace.Replay.StretchPairedPickup

/-!
Stack-B writer and physical scan/writer junction. A block is extracted
from the modulus with a real pass before being sent. Each emitted bit
requires two push instructions. The first block may lose any fixed d
low bits, including its entire width. Stack tails are unrestricted.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Spout

open Gearbox Replay

variable {K J i n d : ℕ} {S : Type} {C : S → Cmd S} {exit : S}
  {w p a b : Bits} {tree : Tree} {e : Wire K}

def emit : Bits → Bits → Bits
  | [],b => b
  | u::us,b => emit us (true::u::b)

theorem append (s t b : Bits) : emit (s++t) b=emit t (emit s b) := by
  induction s generalizing b with
  | nil => rfl
  | cons u us ih => exact ih _

theorem ending (s t b : Bits) :
    emit s (BinaryRun.tape t b)=BinaryRun.tape (s.reverse++t) b := by
  induction s generalizing t with
  | nil => rfl
  | cons u us ih =>
    rw [emit,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (u::t)

abbrev Page (K : ℕ) := Option Bool × Buffer K

def first (f : Page K → S) (exit : S) : Bits → S
  | [] => exit
  | u::us => f (some u,bound K us)

def writer (f : Page K → S) (exit : S) : Page K → Cmd S
  | (some u,r) => .putB u (f (none,r))
  | (none,r) => .putB true (first f exit r.val)

theorem push {f : Page K → S} (h : ∀ j, C (f j)=writer f exit j)
    (s : Bits) (fit : s.length≤K)
    (out : Runs C exit w a (emit s b) tree) :
    Runs C (first f exit s) w a b (timed (2*s.length) tree) := by
  induction s generalizing b with
  | nil => exact out
  | cons u us ih =>
    rw [List.length_cons] at fit
    have small : us.length≤K := by omega
    have ready := ih (b:=true::u::b) small out
    rw [first,List.length_cons,Nat.mul_succ,show 2*us.length+2=2*us.length+1+1 by omega,
      timed_succ,timed_succ]
    exact .putB (by rw [h,writer]) (.putB (by rw [h,writer,BitRace.PowerClass.Stretch.value small]) ready)

abbrev Site (K : ℕ) := Unit ⊕ (Option Bool × Pickup.PC K) ⊕ (Bool × Page K)

def scan (f : Site K → S) (mode : Option Bool) (r : Pickup.PC K) :=
  f (.inr (.inl (mode,r)))

def writeAt (f : Site K → S) (last : Bool) (r : Page K) :=
  f (.inr (.inr (last,r)))

def start (f : Site K → S) (mode : Option Bool) :=
  scan f mode (.entry (mode.isNone,0))

def follow (f : Site K → S) (last : Bool) :=
  if last then start f none else start f (some false)

def skip (d : ℕ) (init : Bool) := if init then d else 0

def dispatch (f : Site K → S) (exit : S) (d : ℕ) :
    Option Bool → Pickup.State K → S
  | none,_ => exit
  | some init,(stop,v) =>
      first (writeAt f stop) (follow f stop) ((Pickup.field K v.val).drop (skip d init))

def instr (e : Wire K) (d : ℕ) (f : Site K → S) (exit : S) : Site K → Cmd S
  | .inl _ => .putB false (start f (some true))
  | .inr (.inl (mode,r)) => Trim.code (Pickup.rule e) (scan f mode)
      (dispatch f exit d mode) r
  | .inr (.inr (stop,r)) => writer (writeAt f stop) (follow f stop) r

def Linked (C : S → Cmd S) (e : Wire K) (d : ℕ) (f : Site K → S) (exit : S) :=
  ∀ j, C (f j)=instr e d f exit j

variable {f : Site K → S}

theorem linkScan (h : Linked C e d f exit) (mode : Option Bool) :
    Trim.Linked C (Pickup.rule e) (scan f mode) (dispatch f exit d mode) :=
  fun r => h (.inr (.inl (mode,r)))

theorem linkWrite (h : Linked C e d f exit) (stop : Bool) :
    ∀ r, C (writeAt f stop r)=writer (writeAt f stop) (follow f stop) r :=
  fun r => h (.inr (.inr (stop,r)))

def chunk (K i n r : ℕ) := (Pickup.field K (n/(2^K)^i)).drop r

theorem width (K i n r : ℕ) : (chunk K i n r).length=K-r := by
  rw [chunk,List.length_drop,Pickup.length]

theorem transfer (h : Linked C e d f exit) (live : i<J) (init : Bool)
    (x y z n t : ℕ)
    (out : Runs C (follow f (last J (2^i))) w (stack (rows e J x y z n t (2^(i+1))) p)
      (emit (chunk K i n (skip d init)) b) tree) :
    Runs C (start f (some init)) w (stack (rows e J x y z n t (2^i)) p) b
      (timed (ReadSigns.cost K J+2*(K-skip d init)) tree) := by
  have v := push (linkWrite h (last J (2^i))) (chunk K i n (skip d init))
    (by rw [width]; omega) out
  rw [width] at v
  rw [timed_add]
  refine Pickup.pass (linkScan h (some init)) (by omega : 0<J) (false,0)
    x y z n t (2^i) ?_
  rw [Pickup.picked _ live,dispatch,Pickup.projected,Bool.toNat_false,Nat.zero_add,
    ← pow_succ' 2 i]
  exact v

theorem restore (h : Linked C e d f exit) (pos : 0<J) (x y z n t : ℕ)
    (out : Runs C exit w (stack (rows e J x y z n t 1) p) b tree) :
    Runs C (start f none) w (stack (rows e J x y z n t (2^J)) p) b
      (timed (ReadSigns.cost K J) tree) := by
  rw [Pickup.invisible]
  apply Pickup.pass (linkScan h none) pos (true,0) x y z n t 0
  exact out

theorem finite (K : ℕ) : Nonempty (Fintype (Site K)) := by
  let _ : Fintype (Buffer K) := (List.finite_length_le Bool K).fintype
  exact ⟨inferInstance⟩

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Spout

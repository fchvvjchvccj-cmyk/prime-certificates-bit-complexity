import BitRace.Replay.Tree

/-! One finite control table, two concrete programs. No instruction can inspect
the final proof or the input length in advance. In particular, the tables do not
depend on the semantic execution trees. -/

namespace BitRace.Replay

inductive Cmd (S : Type) where
  | halt (ok : Bool)
  | read (next : Option Bool → S)
  | toss (next : Bool → S)
  | putA (bit : Bool) (next : S)
  | getA (next : Option Bool → S)
  | putB (bit : Bool) (next : S)
  | getB (next : Option Bool → S)

variable {S : Type}

/-- A complete finite unfolding on one input. A fork must justify both children.
The tree is a proof witness and is never stored on a work tape. -/
inductive Runs (K : S → Cmd S) : S → Bits → Bits → Bits → Tree → Prop where
  | halt {s x a b ok} (h : K s = .halt ok) : Runs K s x a b (.halt ok)
  | read {s x a b j t} (h : K s = .read j)
      (next : Runs K (j x.head?) x.tail a b t) : Runs K s x a b (.tick t)
  | toss {s x a b j l r} (h : K s = .toss j)
      (left : Runs K (j false) x a b l) (right : Runs K (j true) x a b r) :
      Runs K s x a b (.fork l r)
  | putA {s x a b bit q t} (h : K s = .putA bit q)
      (next : Runs K q x (bit :: a) b t) : Runs K s x a b (.tick t)
  | getA {s x a b j t} (h : K s = .getA j)
      (next : Runs K (j a.head?) x a.tail b t) : Runs K s x a b (.tick t)
  | putB {s x a b bit q t} (h : K s = .putB bit q)
      (next : Runs K q x a (bit :: b) t) : Runs K s x a b (.tick t)
  | getB {s x a b j t} (h : K s = .getB j)
      (next : Runs K (j b.head?) x a b.tail t) : Runs K s x a b (.tick t)

abbrev Addr (S : Type) := S ⊕ ((Bool × S) ⊕ Bool)

def active (s : S) : Addr S := .inl s
def emit (bit : Bool) (s : S) : Addr S := .inr (.inl (bit, s))
def finish (ok : Bool) : Addr S := .inr (.inr ok)

/-- Reserve address zero for the actual entry. No initial jump is charged. -/
theorem addresses [Fintype S] (q : S) :
    ∃ k : ℕ, ∃ e : Addr S ≃ Fin (k+1), e (active q) = 0 := by
  classical
  let k := Fintype.card (Addr S) - 1
  have hp : 0 < Fintype.card (Addr S) := Fintype.card_pos_iff.mpr ⟨active q⟩
  let e : Addr S ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by unfold k; omega)
  exact ⟨k, e.trans (Equiv.swap (e (active q)) 0), by simp⟩

/-- In generator mode every coin read is followed by one output instruction.
In verifier mode the halting state first checks for the end of the certificate. -/
def instruction (K : S → Cmd S) (gen : Bool) :
    Addr S → Fin 8 × Bool × (Option Bool → Addr S)
  | .inl s =>
    match K s with
    | .halt ok =>
      if gen then (0, ok, fun _ => active s)
      else (2, false, fun v => finish (ok && v.isNone))
    | .read j => (1, false, fun v => active (j v))
    | .toss j => (2, false, fun v => match v with
        | none => finish false
        | some bit => if gen then emit bit (j bit) else active (j bit))
    | .putA bit q => (3, bit, fun _ => active q)
    | .getA j => (4, false, fun v => active (j v))
    | .putB bit q => (5, bit, fun _ => active q)
    | .getB j => (6, false, fun v => active (j v))
  | .inr (.inl (bit, q)) => (7, bit, fun _ => active q)
  | .inr (.inr ok) => (0, ok, fun _ => finish ok)

variable {k : ℕ}

def compile (e : Addr S ≃ Fin (k+1)) (K : S → Cmd S) (gen : Bool) : Code k :=
  fun pc =>
    let ins := instruction K gen (e.symm pc)
    (ins.1, ins.2.1, fun v => e (ins.2.2 v))

theorem compile_at (e : Addr S ≃ Fin (k+1)) (K : S → Cmd S) (gen : Bool) (s : Addr S) :
    compile e K gen (e s) =
      ((instruction K gen s).1, (instruction K gen s).2.1,
        fun v => e ((instruction K gen s).2.2 v)) := by simp [compile]

end BitRace.Replay

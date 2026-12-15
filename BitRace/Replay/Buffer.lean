import BitRace.Replay.Core

/-! Defer the last d output bits in finite control. d is fixed before the
input is read. On success they are flushed in order. On failure they are
discarded. An overflow writes the oldest pending bit and remembers the new one. -/
namespace BitRace.Replay.Deferred

abbrev Buffer (d : ℕ) := {w : Bits // w.length ≤ d}

variable {S : Type} {d k : ℕ}

noncomputable instance bufferFintype (d : ℕ) : Fintype (Buffer d) := by
  let encode : Buffer d → Σ i : Fin (d+1), List.Vector Bool i.val :=
    fun w => ⟨⟨w.val.length, by have := w.property; omega⟩, ⟨w.val, rfl⟩⟩
  let decode : (Σ i : Fin (d+1), List.Vector Bool i.val) → Bits := fun p => p.2.val
  exact Fintype.ofInjective encode (fun _ _ he => Subtype.ext (congrArg decode he))

def empty (d : ℕ) : Buffer d := ⟨[], Nat.zero_le _⟩

def push (w : Buffer d) (b : Bool) : Option Bool × Buffer d :=
  let ys := w.val ++ [b]
  if h : ys.length ≤ d then (none, ⟨ys, h⟩)
  else (some (ys.headD b), ⟨ys.tail, by
    have := w.property
    simp only [ys, List.length_tail, List.length_append, List.length_cons, List.length_nil]
    omega⟩)

/-- The complete certificate on success, and only the already-spilled
prefix on failure. -/
def record (d : ℕ) (ok : Bool) (z : Bits) :=
  if ok then z else z.take (z.length - d)

theorem record_length (d : ℕ) (ok : Bool) (z : Bits) :
    (record d ok z).length = if ok then z.length else z.length - d := by
  cases ok <;> simp [record, List.length_take]

theorem push_law (w : Buffer d) (b : Bool) (ok : Bool) (z : Bits) :
    record d ok (w.val ++ b :: z) =
      (push w b).1.toList ++ record d ok ((push w b).2.val ++ z) := by
  have assoc : w.val ++ b :: z = (w.val ++ [b]) ++ z := by simp
  rw [assoc]
  unfold push
  dsimp only
  split
  · rfl
  · rename_i overflow
    change record d ok ((w.val ++ [b]) ++ z) = (w.val ++ [b]).headD b ::
      record d ok ((w.val ++ [b]).tail ++ z)
    generalize he : w.val ++ [b] = xs at overflow ⊢
    cases xs with
    | nil => simp at overflow
    | cons a xs =>
      change record d ok (a :: (xs ++ z)) = a :: record d ok (xs ++ z)
      have hl : d ≤ (xs ++ z).length := by
        simp only [List.length_cons] at overflow
        rw [List.length_append]
        omega
      cases ok
      · simp only [record, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rw [Nat.succ_sub hl]
        rfl
      · rfl

abbrev Label (S : Type) (d : ℕ) :=
  (S × Buffer d) ⊕ ((Bool × S × Buffer d) ⊕ Buffer d)
abbrev Ins (S : Type) (d : ℕ) := Fin 8 × Bool × (Option Bool → Label S d)

def active (s : S) (w : Buffer d) : Label S d := .inl (s, w)
def emit (b : Bool) (s : S) (w : Buffer d) : Label S d := .inr (.inl (b, s, w))
def finalState (w : Buffer d) : Label S d := .inr (.inr w)

def next (s : S) : Option Bool × Buffer d → Label S d
  | (none, w) => active s w
  | (some b, w) => emit b s w

def flush : Buffer d → Ins S d
  | ⟨[], _⟩ => (0, true, fun _ => finalState (empty d))
  | ⟨b :: rest, h⟩ => (7, b, fun _ => finalState ⟨rest, by
      simp only [List.length_cons] at h
      omega⟩)

def raw (K : S → Cmd S) : Label S d → Ins S d
  | .inl (s, w) =>
    match K s with
    | .halt ok => if ok then flush w else (0, false, fun _ => active s w)
    | .read j => (1, false, fun v => active (j v) w)
    | .toss j => (2, false, fun v => next (j (v.getD false)) (push w (v.getD false)))
    | .putA b q => (3, b, fun _ => active q w)
    | .getA j => (4, false, fun v => active (j v) w)
    | .putB b q => (5, b, fun _ => active q w)
    | .getB j => (6, false, fun v => active (j v) w)
  | .inr (.inl (b, q, w)) => (7, b, fun _ => active q w)
  | .inr (.inr w) => flush w

def code (e : Label S d ≃ Fin (k+1)) (K : S → Cmd S) : Code k :=
  fun i =>
    let op := raw K (e.symm i)
    (op.1, op.2.1, fun v => e (op.2.2 v))

theorem at_label (e : Label S d ≃ Fin (k+1)) (K : S → Cmd S) (s : Label S d) :
    code e K (e s) = ((raw K s).1, (raw K s).2.1, fun v => e ((raw K s).2.2 v)) := by
  simp [code]

theorem entry [Fintype S] (d : ℕ) (q : S) :
    ∃ k, ∃ e : Label S d ≃ Fin (k+1), e (active q (empty d)) = 0 := by
  classical
  let k := Fintype.card (Label S d) - 1
  have hp := Fintype.card_pos_iff.mpr (show Nonempty (Label S d) from ⟨active q (empty d)⟩)
  let e : Label S d ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by unfold k; omega)
  exact ⟨_, e.trans (Equiv.swap (e (active q (empty d))) 0), by simp⟩

end BitRace.Replay.Deferred

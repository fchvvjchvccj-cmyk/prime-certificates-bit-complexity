import BitRace.Replay.Segments

/-! The finite generator table. The choice is inlined at compile time.
The first test's terminal instruction emits the selected bit. On rejection
this very same write also sets the program counter to the second test. -/

namespace BitRace.Replay.Fallback

variable {S : Type} {k : ℕ}

/-- none = prefix, some (some q) = first test with saved fallback address,
some none = second test. -/
abbrev Phase (S : Type) := Option (Option S)
abbrev Label (S : Type) := (Phase S × S) ⊕ Bool
abbrev Instruction (S : Type) := Fin 8 × Bool × (Option Bool → Label S)

def enter (m : Phase S) (s : S) : Label S := .inl (m, s)

def first (q : S) : Phase S := some (some q)
def second : Phase S := some none

theorem zero_entry [Fintype S] (q : S) :
    ∃ k, ∃ e : Label S ≃ Fin (k+1), e (enter none q) = 0 := by
  classical
  let k := Fintype.card (Label S) - 1
  have hp := Fintype.card_pos_iff.mpr (show Nonempty (Label S) from ⟨enter none q⟩)
  let e : Label S ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by unfold k; omega)
  exact ⟨_, e.trans (Equiv.swap (e (enter none q)) 0), by simp⟩

/-- Off-domain nested tosses reject. They cannot occur in a verified Walk. -/
def ordinary (m : Phase S) : Cmd S → Instruction S
  | .halt ok =>
    match m with
    | some (some q) => (7, !ok, fun _ => if ok then .inr true else enter second q)
    | _ => (0, ok, fun _ => .inr ok)
  | .toss _ => (0, false, fun _ => .inr false)
  | .read j => (1, false, fun v => enter m (j v))
  | .putA b q => (3, b, fun _ => enter m q)
  | .getA j => (4, false, fun v => enter m (j v))
  | .putB b q => (5, b, fun _ => enter m q)
  | .getB j => (6, false, fun v => enter m (j v))

def dispatch (K : S → Cmd S) (m : Phase S) : Cmd S → Instruction S
  | .toss j => match m with
    | none => ordinary (first (j true)) (K (j false))
    | some _ => (0, false, fun _ => .inr false)
  | op => ordinary m op

def raw (K : S → Cmd S) : Label S → Instruction S
  | .inl (m, s) => dispatch K m (K s)
  | .inr ok => (0, ok, fun _ => .inr ok)

def code (e : Label S ≃ Fin (k+1)) (K : S → Cmd S) : Code k :=
  fun i =>
    let op := raw K (e.symm i)
    (op.1, op.2.1, fun v => e (op.2.2 v))

theorem at_label (e : Label S ≃ Fin (k+1)) (K : S → Cmd S) (label : Label S) :
    code e K (e label) =
      ((raw K label).1, (raw K label).2.1, fun v => e ((raw K label).2.2 v)) := by
  simp [code]

variable (e : Label S ≃ Fin (k+1)) {K : S → Cmd S}

def exec (e : Label S ≃ Fin (k+1)) (K : S → Cmd S) (m : Phase S)
    (c : Config S) (o : Bits) (u : ℕ) :=
  loop (code e K) true u (e (enter m c.pc)) c.x [] c.a c.b o

theorem exec_step {c d : Config S} (h : move K c = .step d) (m : Phase S)
    (o : Bits) (u : ℕ) : exec e K m c o (u+1) = exec e K m d o u := by
  unfold exec
  rw [loop_step, at_label, enter, raw]
  cases he : K c.pc <;> simp [move, he] at h
  all_goals subst d; rfl

theorem Walk.fuel {c d : Config S} {i : ℕ} (h : Walk K c d i) (m : Phase S)
    (o : Bits) (u : ℕ) :
    exec e K m c o u = if i ≤ u then exec e K m d o (u-i) else none := by
  induction h generalizing u with
  | nil => simp
  | cons step _ ih =>
    cases u with
    | zero => simp [exec]
    | succ u => rw [exec_step e step, ih]; simp

theorem dispatch_first (K : S → Cmd S) (q : S) (op : Cmd S) :
    dispatch K (first q) op = ordinary (first q) op := by cases op <;> rfl

/-- A fixed table jumps directly into the first instruction at the choice.
It spends no time reading a random bit or speculatively writing a certificate. -/
theorem inline_first {c : Config S} {j : Bool → S} (h : K c.pc = .toss j) (u : ℕ) :
    exec e K none c [] u =
    exec e K (first (j true)) {c with pc := j false} [] u := by
  cases u with
  | zero => rfl
  | succ u =>
    simp only [exec, loop_step, at_label, enter, raw, h, dispatch_first]
    rfl

theorem hit {c : Config S} (h : K c.pc = .halt true) (q : S) (u : ℕ) :
    exec e K (first q) c [] u =
      if 2 ≤ u then some (true, [false]) else none := by
  cases u with
  | zero => rfl
  | succ u =>
    unfold exec
    rw [loop_step, at_label, enter, raw, h]
    change loop (code e K) true u (e (.inr true)) c.x [] c.a c.b [false] = _
    cases u with
    | zero => rfl
    | succ u =>
      rw [loop_step, at_label, raw, ite_eq_left (by omega : 2 ≤ u + 1 + 1)]
      rfl

/-- No stack or tape is rewound here. -/
theorem miss {c : Config S} (h : K c.pc = .halt false) (q : S) (u : ℕ) :
    exec e K (first q) c [] (u+1) =
      exec e K second {c with pc := q} [true] u := by
  unfold exec
  rw [loop_step, at_label, enter, raw, h]
  rfl

theorem stop_second {c : Config S} {ok : Bool} (h : K c.pc = .halt ok) (u : ℕ) :
    exec e K second c [true] u =
      if 1 ≤ u then some (ok, [true]) else none := by
  cases u with
  | zero => rfl
  | succ u =>
    unfold exec
    rw [loop_step, at_label, enter, raw, h, ite_eq_left (by omega : 1 ≤ u+1)]
    rfl

end BitRace.Replay.Fallback

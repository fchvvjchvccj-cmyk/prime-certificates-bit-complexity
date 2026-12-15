import BitRace.Replay.TwoTests

/-! A fixed-state sampler for a single high-bit-marked base. The whole
integer is read once. Every eight input bits trigger three choices, and the
end marker triggers one last choice. No length oracle or unary counter. -/
namespace BitRace.WordScan

open Replay

def phase (i : Fin 8) : Fin 8 := ⟨(i.val + 3) % 8, Nat.mod_lt _ (by decide)⟩
def digits (i : Fin 8) (b : ℕ) := 1 + (i.val + 3*b)/8
def width (b : ℕ) := 1 + 3*b/8

theorem digits_zero (i : Fin 8) : digits i 0 = 1 := by unfold digits; omega

theorem digits_step (i : Fin 8) (b : ℕ) :
    digits i (b+1) = if 8 ≤ i.val+3 then digits (phase i) b + 1 else digits (phase i) b := by
  simp only [digits, phase]
  split <;> omega

inductive Control where
  | read (i : Fin 8)
  | save (i : Fin 8) (v : Bool)
  | draw (i : Fin 8)
  | write (i : Fin 8) (v : Bool)
  | last
  | lastWrite (v : Bool)
  | mark

/-- Fixed size. In particular the state count does not grow with b. -/
private def tags : Control → Fin 8 × Fin 8 × Bool
  | .read i => (0,i,false)
  | .save i v => (1,i,v)
  | .draw i => (2,i,false)
  | .write i v => (3,i,v)
  | .last => (4,0,false)
  | .lastWrite v => (5,0,v)
  | .mark => (6,0,false)

noncomputable instance : Fintype Control :=
  Fintype.ofInjective tags (by intro i j h; cases i <;> cases j <;> simp_all [tags])

variable {S : Type}

def embed : Cmd S → Cmd (S ⊕ Control)
  | .halt ok => .halt ok
  | .read j => .read (fun v => .inl (j v))
  | .toss j => .toss (fun v => .inl (j v))
  | .putA v s => .putA v (.inl s)
  | .getA j => .getA (fun v => .inl (j v))
  | .putB v s => .putB v (.inl s)
  | .getB j => .getB (fun v => .inl (j v))

def controller (K : S → Cmd S) (q : S) : S ⊕ Control → Cmd (S ⊕ Control)
  | .inl s => embed (K s)
  | .inr (.read i) => .read (fun v => match v with
      | none => .inr .last
      | some b => .inr (.save i b))
  | .inr (.save i b) => .putA b
      (if 8 ≤ i.val+3 then .inr (.draw (phase i)) else .inr (.read (phase i)))
  | .inr (.draw i) => .toss (fun v => .inr (.write i v))
  | .inr (.write i v) => .putB v (.inr (.read i))
  | .inr .last => .toss (fun v => .inr (.lastWrite v))
  | .inr (.lastWrite v) => .putB v (.inr .mark)
  | .inr .mark => .putB true (.inl q)

private theorem embed_run {K : S → Cmd S} (q : S) {p x a b t}
    (h : Runs K p x a b t) : Runs (controller K q) (.inl p) x a b t := by
  induction h with
  | halt h => exact .halt (by rw [controller,h]; rfl)
  | read h _ ih => exact .read (by rw [controller,h]; rfl) ih
  | toss h _ _ l r => exact .toss (by rw [controller,h]; rfl) l r
  | putA h _ ih => exact .putA (by rw [controller,h]; rfl) ih
  | putB h _ ih => exact .putB (by rw [controller,h]; rfl) ih
  | getA h _ ih => exact .getA (by rw [controller,h]; rfl) ih
  | getB h _ ih => exact .getB (by rw [controller,h]; rfl) ih

def loadTree (i : Fin 8) (x : Bits) (f : Bits → Tree) : Tree :=
  match x with
  | [] => .tick (.fork (.tick (.tick (f [false]))) (.tick (.tick (f [true]))))
  | _ :: xs => .tick (.tick (if 8 ≤ i.val+3 then
      .fork (.tick (loadTree (phase i) xs (fun z => f (false :: z))))
        (.tick (loadTree (phase i) xs (fun z => f (true :: z))))
    else loadTree (phase i) xs f))

theorem load_run (K : S → Cmd S) (q : S) (i : Fin 8) (x a b : Bits) (f : Bits → Tree)
    (tail : ∀ z : Bits, z.length = digits i x.length →
      Runs K q [] (x.reverse ++ a) (true :: (z.reverse ++ b)) (f z)) :
    Runs (controller K q) (.inr (.read i)) x a b (loadTree i x f) := by
  induction x generalizing i a b f with
  | nil =>
    have h (d : Bool) := embed_run q (tail [d] (digits_zero i).symm)
    rw [loadTree]
    exact .read rfl (.toss rfl (.putB rfl (.putB rfl (h false)))
      (.putB rfl (.putB rfl (h true))))
  | cons v xs ih =>
    rw [loadTree]
    apply Runs.read rfl
    by_cases h : 8 ≤ i.val+3
    · rw [ite_eq_left h]
      apply Runs.putA (bit := v) (q := .inr (.draw (phase i))) (by simp [controller,h])
      have branch (d : Bool) := ih (phase i) (v :: a) (d :: b)
        (fun z => f (d :: z)) (by
          intro z hz
          simpa using tail (d :: z) (by rw [List.length_cons, List.length_cons, digits_step,
            ite_eq_left h, hz]))
      exact .toss rfl (.putB rfl (branch false)) (.putB rfl (branch true))
    · rw [ite_eq_right h]
      apply Runs.putA (bit := v) (q := .inr (.read (phase i))) (by simp [controller,h])
      exact ih (phase i) (v :: a) b f (fun z hz => by
        simpa using tail z (by rw [List.length_cons, digits_step, ite_eq_right h]; exact hz))

/-- On a deterministic continuation the random words are exactly the
fixed-width words. The last choice guarantees a nonempty certificate. -/
theorem load_leaves (i : Fin 8) (x z : Bits) (f : Bits → Tree)
    (det : ∀ z, (f z).leaves = {[]}) :
    z ∈ (loadTree i x f).leaves ↔ z.length = digits i x.length := by
  induction x generalizing i z f with
  | nil =>
    rw [loadTree, List.length_nil, digits_zero]
    cases z with
    | nil => simp [Tree.leaves]
    | cons d z => cases d <;> simp [Tree.leaves, det]
  | cons v xs ih =>
    rw [loadTree, List.length_cons, digits_step, Tree.leaves, Tree.leaves]
    split
    · cases z with
      | nil => simp
      | cons d z =>
        cases d
        · rw [Tree.left_mem, Tree.leaves, ih _ _ _ (fun y => det (false :: y))]
          simp
        · rw [Tree.right_mem, Tree.leaves, ih _ _ _ (fun y => det (true :: y))]
          simp
    · exact ih _ _ _ det

/-- Before entering the continuation: b input reads, b A-writes, d coin
reads, d B-writes, one EOF and one high-bit marker. -/
theorem load_time (i : Fin 8) (x z : Bits) (f : Bits → Tree)
    (len : z.length = digits i x.length) :
    (loadTree i x f).time z = 2*x.length + 2*z.length + 2 + (f z).time [] ∧
      (loadTree i x f).accept z = (f z).accept [] := by
  induction x generalizing i z f with
  | nil =>
    rw [List.length_nil, digits_zero] at len
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp len
    cases d <;> simp [loadTree, Tree.time, Tree.accept] <;> omega
  | cons v xs ih =>
    rw [List.length_cons, digits_step] at len
    rw [loadTree]
    split at len
    next h =>
      rw [ite_eq_left h]
      cases z with
      | nil => simp at len
      | cons d z =>
        rw [List.length_cons, Nat.succ_inj] at len
        obtain ⟨time, accept⟩ := ih (phase i) z (fun y => f (d :: y)) len
        cases d <;> simp only [Tree.time, Tree.accept, List.length_cons, time, accept, and_true] <;>
          omega
    next h =>
      rw [ite_eq_right h]
      obtain ⟨time, accept⟩ := ih (phase i) z f len
      simp only [Tree.time, Tree.accept, List.length_cons, time, accept, and_true]
      omega

end BitRace.WordScan

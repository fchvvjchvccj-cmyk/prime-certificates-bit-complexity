import BitRace.Replay.Segments

/-! A concrete test of non-vacuity. Monitor the second low bit in the
finite control of a skip-free decider, without extra tape operations.
No promise about the speed of that decider is made. -/
namespace BitRace.Replay.Fallback.Tagged

open Machines
variable {S : Type}

/-- The four control states mean: no bit yet, one bit, or the remembered value. -/
abbrev Tag := Option (Option Bool)
abbrev Space (S : Type) := (S × Tag) ⊕ Bool

def next (s : Tag) (b : Option Bool) : Tag :=
  match s with
  | none => some none
  | some none => some (some (b.getD false))
  | some (some _) => s

def value (s : Tag) (x : Bits) : Bool :=
  match s with
  | none => x.tail.head?.getD false
  | some none => x.head?.getD false
  | some (some b) => b

theorem next_value (s : Tag) (x : Bits) :
    value (next s x.head?) x.tail = value s x := by
  rcases s with _ | (_ | b) <;> rfl

def route (ok remember : Bool) (bit : Bool) : Space S := .inr (ok && (bit == remember))

def monitor (P : S → UniformPair.Cmd S) : Space S → Cmd (Space S)
  | .inr answer => .halt answer
  | .inl (s, tag) =>
    match P s with
    | .stop ok => .toss (route ok (value tag []))
    | .read j => .read (fun b => .inl (j b, next tag b))
    | .putA v q => .putA v (.inl (q, tag))
    | .getA j => .getA (fun b => .inl (j b, tag))
    | .putB v q => .putB v (.inl (q, tag))
    | .getB j => .getB (fun b => .inl (j b, tag))
    | .skip _ => .halt false

def state (s : S) (tag : Tag) (x a b : Bits) : Config (Space S) :=
  ⟨.inl (s, tag), x, a, b⟩

/-- If the monitor has not observed enough bits to return the right tag,
the verdict is unchanged by every extension of the unread integer. -/
theorem simulate {P : S → UniformPair.Cmd S} {s : S} {x a b : Bits}
    {v : Bool} {t z : ℕ} (h : Trace P v s x a b t z) (hz : z = 0) (tag : Tag) :
    ∃ pivot d, Walk (monitor P) (state s tag x a b) pivot (t - 1) ∧
      monitor P pivot.pc = .toss (route v d) ∧
      (d = value tag x ∨ x ≠ [] ∧ ∀ suffix : Bits,
        UniformPair.eval P t s (x ++ suffix) a b = some v) := by
  induction h generalizing tag with
  | @stop s x a b stop =>
    refine ⟨_, value tag [], .nil _, ?_, ?_⟩
    · simp [state, monitor, stop]
    · by_cases empty : x = []
      · exact .inl (by rw [empty])
      · exact .inr ⟨empty, fun suffix => by rw [UniformPair.eval, stop]⟩
  | skip => contradiction
  | @read s x a b j t z ins tail ih =>
    obtain ⟨pivot, d, run, final, he⟩ := ih hz (next tag x.head?)
    have pos := tail.lt
    refine ⟨pivot, d, ?_, final, ?_⟩
    · rw [show t + 1 - 1 = (t - 1) + 1 by omega]
      exact .cons (by simp [move, state, monitor, ins]) run
    · rcases he with he | ⟨nonempty, same⟩
      · exact .inl (he.trans (next_value tag x))
      · cases x with
        | nil => exact (nonempty rfl).elim
        | cons w xs =>
          exact .inr ⟨by simp, fun suffix => by rw [UniformPair.eval, ins]; exact same suffix⟩
  | putA ins tail ih | getA ins tail ih | putB ins tail ih | getB ins tail ih =>
    obtain ⟨pivot, d, run, final, he⟩ := ih hz tag
    have pos := tail.lt
    refine ⟨pivot, d, ?_, final, ?_⟩
    · rw [Nat.add_sub_cancel, (Nat.sub_add_cancel (Nat.succ_le_of_lt
        (lt_of_le_of_lt (Nat.zero_le _) pos))).symm]
      exact .cons (by simp [move, state, monitor, ins]) run
    · rcases he with he | ⟨nonempty, same⟩
      · exact .inl he
      · exact .inr ⟨nonempty, fun suffix => by rw [UniformPair.eval, ins]; exact same suffix⟩

/-- Every correct prime verdict must distinguish p from the composite
obtained by concatenating two copies of its low-bit-first representation. -/
theorem prime_tag {P : S → UniformPair.Cmd S} {q : S} {duration : ℕ → ℕ}
    (decider : ∀ n : ℕ, Trace P (decide n.Prime) q n.bits [] [] (duration n) 0)
    (n : ℕ) :
    ∃ pivot, Walk (monitor P) (state q none n.bits [] []) pivot (duration n - 1) ∧
      monitor P pivot.pc = .toss (route (decide n.Prime) (value none n.bits)) := by
  obtain ⟨pivot, d, run, final, info⟩ := simulate (decider n) rfl none
  refine ⟨pivot, run, ?_⟩
  rw [final]
  by_cases hp : n.Prime
  · rcases info with eq | ⟨_, same⟩
    · rw [eq]
    · let m := n + 2 ^ n.size * n
      have hd : n ∣ m := dvd_add (dvd_refl _) (dvd_mul_left _ _)
      have hnm : n < m := Nat.lt_add_of_pos_right (Nat.mul_pos (by positivity) hp.pos)
      have bad : ¬ m.Prime := fun h => (h.eq_one_or_self_of_dvd _ hd).elim hp.ne_one hnm.ne
      have eq := same n.bits
      rw [← EF.bits_join] at eq
      change UniformPair.eval P (duration n) q m.bits [] [] = some (decide n.Prime) at eq
      rw [(decider m).source] at eq
      split at eq <;> simp [hp, bad] at eq
  · simp only [decide_eq_false hp]
    rfl

end BitRace.Replay.Fallback.Tagged

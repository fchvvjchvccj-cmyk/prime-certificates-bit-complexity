import RaceBatchGate

/-! 读空后直接分流，表内可判定时无需进入算术后端。 -/
namespace BitRace.PlusTrace.Batch.Gate
open Replay Replay.TwoTests EF.Criterion.Sweep Cross.Read

inductive PC where
  | start
  | read (r : State)
  | save (r : State) (b : Bool)
  | stop (v : Bool)
  deriving Fintype

variable {S : Type} {M : S → Cmd S} {q : S}

def finish (q : S) : Option Bool → PC ⊕ S
  | some b => .inl (.stop b)
  | none => .inr q

def table (M : S → Cmd S) (q : S) : PC ⊕ S → Cmd (PC ⊕ S)
  | .inr s => match M s with
    | .halt b => .halt b
    | .read j => .read (fun v => .inr (j v))
    | .toss j => .toss (fun v => .inr (j v))
    | .putA v p => .putA v (.inr p)
    | .getA j => .getA (fun v => .inr (j v))
    | .putB v p => .putB v (.inr p)
    | .getB j => .getB (fun v => .inr (j v))
  | .inl .start => .toss (fun _ => .inl (.read (init 1)))
  | .inl (.stop b) => .halt b
  | .inl (.read r) => .read fun
    | none => finish q (answer r)
    | some b => .inl (.save (advance r b) b)
  | .inl (.save r b) => .putA b (.inl (.read r))

theorem embed {s : S} {x a b : Bits} {t : Tree} (h : Runs M s x a b t) :
    Runs (table M q) (.inr s) x a b t := by
  induction h with
  | halt h => exact .halt (by rw [table,h])
  | read h _ ih => exact .read (by rw [table,h]) ih
  | toss h _ _ l r => exact .toss (by rw [table,h]) l r
  | putA h _ ih => exact .putA (by rw [table,h]) ih
  | putB h _ ih => exact .putB (by rw [table,h]) ih
  | getA h _ ih => exact .getA (by rw [table,h]) ih
  | getB h _ ih => exact .getB (by rw [table,h]) ih

theorem walk {x a : Bits} {r : State} {t : Tree}
    (h : Runs (table M q) (finish q (answer (x.foldl advance r))) [] (x.reverse ++ a) [] t) :
    Runs (table M q) (.inl (.read r)) x a [] (timed (2*x.length+1) t) := by
  induction x generalizing r a with
  | nil => exact .read rfl h
  | cons b x ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at h
    rw [List.length_cons,show 2*(x.length+1)+1=2*x.length+1+1+1 by omega,timed_succ,timed_succ]
    exact .read rfl (.putA rfl (ih h))

theorem run {n : ℕ} {t : Tree}
    (h : Runs (table M q) (finish q (direct n)) [] n.bits.reverse [] t) :
    Runs (table M q) (.inl (.read (init 1))) n.bits [] [] (timed (2*n.size+1) t) := by
  have hh := walk (M := M) (q := q) (x := n.bits) (a := []) (r := init 1) (t := t)
    (by rw [readout,List.append_nil];exact h)
  simpa [Nat.size_eq_bits_len] using hh

theorem fast {n : ℕ} {v : Bool} (h : direct n=some v) (M : S → Cmd S) (q : S) :
    Runs (table M q) (.inl (.read (init 1))) n.bits [] [] (ticks (2*n.size+1) v) := by
  rw [← Nat.add_zero (2*n.size+1),← Route.Backend.before]
  apply run
  rw [h]
  exact .halt rfl

end BitRace.PlusTrace.Batch.Gate

import RaceLiftTag

/-! 一遍读取、复制并识别有界三进赋值，两个首位选择共享同一个入口。 -/
namespace BitRace.PlusTrace.Lift.Read
open Replay EF.Criterion.Sweep

inductive PC (B : ℕ) where
  | start
  | read (r : Tag B)
  | save (r : Tag B) (b : Bool)
  deriving Fintype

variable {B : ℕ} {S : Type} {M : S → Cmd S} {q : ℕ → S}

def table (M : S → Cmd S) (q : ℕ → S) : PC B ⊕ S → Cmd (PC B ⊕ S)
  | .inr s => match M s with
    | .halt b => .halt b
    | .read j => .read (fun v => .inr (j v))
    | .toss j => .toss (fun v => .inr (j v))
    | .putA v p => .putA v (.inr p)
    | .getA j => .getA (fun v => .inr (j v))
    | .putB v p => .putB v (.inr p)
    | .getB j => .getB (fun v => .inr (j v))
  | .inl .start => .toss (fun _ => .inl (.read .first))
  | .inl (.read r) => .read fun
    | none => .inr (q (output r))
    | some b => .inl (.save (advance r b) b)
  | .inl (.save r b) => .putA b (.inl (.read r))

theorem embed {s : S} {x a b : Bits} {t : Tree} (h : Runs M s x a b t) :
    Runs (table (B := B) M q) (.inr s) x a b t := by
  induction h with
  | halt h => exact .halt (by rw [table,h])
  | read h _ ih => exact .read (by rw [table,h]) ih
  | toss h _ _ l r => exact .toss (by rw [table,h]) l r
  | putA h _ ih => exact .putA (by rw [table,h]) ih
  | putB h _ ih => exact .putB (by rw [table,h]) ih
  | getA h _ ih => exact .getA (by rw [table,h]) ih
  | getB h _ ih => exact .getB (by rw [table,h]) ih



theorem walk {x a : Bits} {r : Tag B} {t : Tree}
    (h : Runs M (q (output (x.foldl advance r))) [] (x.reverse ++ a) [] t) :
    Runs (table M q) (.inl (.read r)) x a [] (timed (2*x.length+1) t) := by
  induction x generalizing r a with
  | nil => exact .read rfl (embed h)
  | cons b x ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at h
    rw [List.length_cons,show 2*(x.length+1)+1=2*x.length+1+1+1 by omega,timed_succ,timed_succ]
    exact .read rfl (.putA rfl (ih h))

theorem run {n : ℕ} {t : Tree}
    (h : Runs M (q (depth B ((n+1)/4))) [] n.bits.reverse [] t) :
    Runs (table (B := B) M q) (.inl (.read .first)) n.bits [] [] (timed (2*n.size+1) t) := by
  have hh := walk (M := M) (q := q) (x := n.bits) (a := []) (r := Tag.first (B := B)) (t := t)
    (by rw [head,List.append_nil];exact h)
  simpa [Nat.size_eq_bits_len] using hh

end BitRace.PlusTrace.Lift.Read

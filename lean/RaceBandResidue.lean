import RaceBandClock

/-! 分流出口 A 为高位在上。转到 B 的同时按模 24 累积，
    最后一个空弹直接进入后继。 -/
namespace BitRace.PlusTrace.Band.Residue

open Route Replay Replay.TwoTests EF.Criterion.Sweep

abbrev R := Fin 24
def reduce (a : ℕ) : R := ⟨a%24,Nat.mod_lt _ (by decide)⟩
def nextR (r : R) (b : Bool) := reduce (2*r.val+b.toNat)

theorem residue (n : ℕ) : n.bits.reverse.foldl nextR (reduce 0) = reduce n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n;rfl
    have step (b : Bool) (m : ℕ) (h : n = Nat.bit b m) : n.bits.reverse.foldl nextR (reduce 0) = reduce n := by
      have he := h
      rw [Nat.bit_val] at he
      rw [h,Nat.bits_append_bit _ _ (by cases b <;> simp_all),List.reverse_cons,List.foldl_append,ih m (by omega)]
      simp only [List.foldl_cons,List.foldl_nil,nextR,Nat.bit_val]
      apply Fin.ext
      change (2*(m%24)+b.toNat)%24 = (2*m+b.toNat)%24
      omega
    rcases Nat.even_or_odd n with ⟨m,h⟩|⟨m,h⟩
    · exact step false m (by rw [Nat.bit_val];simp;omega)
    · exact step true m (by rw [Nat.bit_val];simp;omega)

inductive PC where
  | read (r : R)
  | save (r : R) (b : Bool)
  deriving Fintype

variable {S : Type} {M : S → Cmd S} {q : R → S}

def table (M : S → Cmd S) (q : R → S) : PC ⊕ S → Cmd (PC ⊕ S)
  | .inr s => match M s with
    | .halt b => .halt b
    | .read j => .read (fun v => .inr (j v))
    | .toss j => .toss (fun v => .inr (j v))
    | .putA v p => .putA v (.inr p)
    | .getA j => .getA (fun v => .inr (j v))
    | .putB v p => .putB v (.inr p)
    | .getB j => .getB (fun v => .inr (j v))
  | .inl (.read r) => .getA fun
    | none => .inr (q r)
    | some b => .inl (.save (nextR r b) b)
  | .inl (.save r b) => .putB b (.inl (.read r))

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


theorem walk {a b : Bits} {r : R} {t : Tree}
    (h : Runs M (q (a.foldl nextR r)) [] [] (a.reverse ++ b) t) :
    Runs (table M q) (.inl (.read r)) [] a b (timed (2*a.length+1) t) := by
  induction a generalizing r b with
  | nil => exact .getA rfl (embed h)
  | cons d a ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at h
    rw [List.length_cons,show 2*(a.length+1)+1=2*a.length+1+1+1 by omega,timed_succ,timed_succ]
    exact .getA rfl (.putB rfl (ih h))

theorem run {n : ℕ} {t : Tree} (h : Runs M (q (reduce n)) [] [] n.bits t) :
    Runs (table M q) (.inl (.read (reduce 0))) [] n.bits.reverse [] (timed (2*n.size+1) t) := by
  have hh := walk (M := M) (q := q) (a := n.bits.reverse) (b := []) (r := reduce 0) (t := t)
    (by rw [residue,List.reverse_reverse,List.append_nil];exact h)
  simpa [Nat.size_eq_bits_len] using hh

def backend (M : S → Cmd S) (q : R → S) (W : ℕ → ℕ)
    (trace : ∀ n : ℕ, Runs M (q (reduce n)) [] [] n.bits (ticks (W n) (both n))) :
    Backend (PC ⊕ S) :=
  adapt (table M q) (fun _ => .inl (.read (reduce 0))) (fun n => 2*n.size+1+W n) (by
    intro n
    rw [← Backend.before]
    exact run (trace n))

end BitRace.PlusTrace.Band.Residue

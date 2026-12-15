import tools.e3.ExtraTriple

/-! 读入时计数 b−1 模指定常数。只对选中三项数改变等距检查的末端模式。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch
variable {g' : ℕ}

abbrev Meter (m : ℕ) := Cursor × Fin (m+1)
def init (m : ℕ) : Meter m := (start,0)
def advance (c : Meter m) (x : Bool) : Meter m :=
  (watch c.1 x,⟨(c.2.val+1)%(m+1),Nat.mod_lt _ (by omega)⟩)
def meter (m n : ℕ) := n.bits.tail.foldl advance (init m)

theorem register (c : Meter m) (w : Bits) :
    (w.foldl advance c).1 = w.foldl watch c.1 ∧
    (w.foldl advance c).2.val = (c.2.val+w.length)%(m+1) := by
  induction w generalizing c with
  | nil => simp [Nat.mod_eq_of_lt c.2.isLt]
  | cons x w ih =>
    rw [List.foldl_cons,List.foldl_cons,List.length_cons]
    obtain ⟨a,b⟩ := ih (advance c x)
    refine ⟨a,?_⟩
    rw [b]
    change ((c.2.val+1)%(m+1)+w.length)%(m+1) = _
    rw [Nat.mod_add_mod,show c.2.val+1+w.length=c.2.val+(w.length+1) by omega]

theorem meter_eq (m n : ℕ) :
    (meter m n).1 = summary n ∧ (meter m n).2.val = (n.size-1)%(m+1) := by
  obtain ⟨a,b⟩ := register (init m) n.bits.tail
  refine ⟨a,?_⟩
  simpa [init,Nat.size_eq_bits_len,meter] using b

inductive ReadPlus (m : ℕ) where
  | one | head | next (c : Meter m) | save (c : Meter m) (x : Bool)
  deriving Fintype

def storePlus (s : Meter m → S) (L : S → Cmd S) :
    (ReadPlus m ⊕ Unit) ⊕ S → Cmd ((ReadPlus m ⊕ Unit) ⊕ S)
  | .inl (.inl .one) => .putA true (.inl (.inl .head))
  | .inl (.inl .head) => .read (fun v => match v with
      | some x => .inl (.inl (.save (init m) x))
      | none => .inl (.inr ()))
  | .inl (.inl (.next c)) => .read (fun v => match v with
      | some x => .inl (.inl (.save c x))
      | none => .inr (s (c)))
  | .inl (.inl (.save c x)) => .putA x (.inl (.inl (.next (advance c x))))
  | .inl (.inr _) => .halt false
  | .inr q => lift (L q)

theorem transmit (s : Meter m → S) {q : S}
    (r : Runs L q u a v tree) : Runs (storePlus s L) (.inr q) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [storePlus,h];rfl)
  | read h _ ih => exact .read (by rw [storePlus,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [storePlus,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [storePlus,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [storePlus,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [storePlus,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [storePlus,h];rfl) ih

theorem carryPlus (s : Meter m → S) (w : Bits) (c : Meter m)
    (r : Runs L (s (w.foldl advance c)) [] (w.reverse++a) v tree) :
    Runs (storePlus s L) (.inl (.inl (.next c))) w a v (timed (2*w.length+1) tree) := by
  induction w generalizing a c with
  | nil => rw [timed_succ];exact .read rfl (transmit s r)
  | cons x w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,show 2*(w.length+1)+1=2*w.length+1+1+1 by omega,
      timed_succ,timed_succ]
    exact .read rfl (.putA rfl (ih (advance c x) r))

theorem carryPlus_odd (s : Meter m → S) (hn : Odd n) (big : 1 < n)
    (r : Runs L (s (meter m n)) [] n.bits.reverse [] tree) :
    Runs (storePlus s L) (.inl (.inl .one)) n.bits.tail [] [] (timed (2*n.size) tree) := by
  have original := OddPlan.odd_bits (Nat.odd_iff.mp hn)
  have head : n.bits = true :: n.bits.tail := by rw [original];rfl
  have high := Nat.lt_size.mpr (show 2^1 ≤ n by omega)
  have len := Nat.size_eq_bits_len n
  unfold meter at r
  generalize hw : n.bits.tail = w at head r ⊢
  rw [head] at r len
  cases w with
  | nil => simp at len;omega
  | cons x w =>
    simp only [List.length_cons] at len
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [show 2*n.size=2*w.length+1+1+1+1 by omega,timed_succ,timed_succ,timed_succ]
    exact .putA rfl (.read rfl (.putA rfl (carryPlus s w (advance (init m) x) r)))




end BitRace.Replay.Composite.ShapeTest

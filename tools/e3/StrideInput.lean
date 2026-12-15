import tools.e3.StrideClock

/-! 整数带直接读入。偶数走现有 OddPlan 快路，1 在空尾时拒绝。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

inductive Read where
  | one | head | next | save (x : Bool)
  deriving Fintype

def readInput (s : S) (L : S → Cmd S) : (Read ⊕ Unit) ⊕ S → Cmd ((Read ⊕ Unit) ⊕ S)
  | .inl (.inl .one) => .putA true (.inl (.inl .head))
  | .inl (.inl .head) => .read (fun v => match v with
      | some x => .inl (.inl (.save x))
      | none => .inl (.inr ()))
  | .inl (.inl .next) => .read (fun v => match v with
      | some x => .inl (.inl (.save x))
      | none => .inr s)
  | .inl (.inl (.save x)) => .putA x (.inl (.inl .next))
  | .inl (.inr _) => .halt false
  | .inr q => lift (L q)

theorem loaded (s : S) {q : S}
    (r : Runs L q u a v tree) : Runs (readInput s L) (.inr q) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [readInput,h];rfl)
  | read h _ ih => exact .read (by rw [readInput,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [readInput,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [readInput,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [readInput,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [readInput,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [readInput,h];rfl) ih

theorem reading (s : S) (w : Bits) (r : Runs L s [] (w.reverse++a) v tree) :
    Runs (readInput s L) (.inl (.inl .next)) w a v (timed (2*w.length+1) tree) := by
  induction w generalizing a with
  | nil => rw [timed_succ];exact .read rfl (loaded s r)
  | cons x w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,show 2*(w.length+1)+1=2*w.length+1+1+1 by omega,
      timed_succ,timed_succ]
    exact .read rfl (.putA rfl (ih r))

theorem input_odd (s : S) (hn : Odd n) (big : 1 < n)
    (r : Runs L s [] n.bits.reverse [] tree) :
    Runs (readInput s L) (.inl (.inl .one)) n.bits.tail [] [] (timed (2*n.size) tree) := by
  have original := OddPlan.odd_bits (Nat.odd_iff.mp hn)
  have head : n.bits = true :: n.bits.tail := by rw [original];rfl
  have high := Nat.lt_size.mpr (show 2^1 ≤ n by omega)
  have len := Nat.size_eq_bits_len n
  generalize hw : n.bits.tail = w at head ⊢
  rw [head] at r len
  cases w with
  | nil => simp at len;omega
  | cons x w =>
    simp only [List.length_cons] at len
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [show 2*n.size=2*w.length+1+1+1+1 by omega,timed_succ,timed_succ,timed_succ]
    exact .putA rfl (.read rfl (.putA rfl (reading _ _ r)))

structure Tail (S : Type) where
  P : S → Cmd S
  q : S
  tree : ℕ → Tree
  run : ∀ n : ℕ, Odd n → 1 < n → Runs P q [] n.bits.reverse [] (tree n)

abbrev Front (S : Type) := (Read ⊕ Unit) ⊕ Board (Unit ⊕ S)
def program (J : Tail S) : Front S → Cmd (Front S) :=
  readInput (.inl .init) (wrap (Early.choose J.q) (SingleLate.Wheel.back J.P))

def label (b j : ℕ) := 2*b + bill b j
def outcome (J : Tail S) (n : ℕ) (y : Bool) := if y then Tree.halt false else J.tree n

theorem route (J : Tail S) (hn : Odd n) (big : 1 < n) :
    ∃ y j, (y = true ↔ detects n) ∧ 0 < j ∧ j ≤ rounds n.size ∧
      Runs (program J) (.inl (.inl .one)) n.bits.tail [] []
        (timed (label n.size j) (outcome J n y)) := by
  obtain ⟨y,j,eq,lo,hi,run⟩ := measured hn big
  refine ⟨y,j,eq,lo,hi,?_⟩
  rw [label,timed_add]
  apply input_odd _ hn big
  apply run
  cases y with
  | true => exact .halt rfl
  | false => exact SingleLate.Wheel.keep (J.run n hn big)

end BitRace.Replay.Composite.Stride

import tools.e3.ShapeTwo

/-! 整数带与首轮判断合用同一批读写指令。无需深扫的输入直接跳入原后继。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

inductive Port where
  | one | head | next (c : Cursor) | save (c : Cursor) (x : Bool)
  deriving Fintype

def reader (s : Option Bool → S) (L : S → Cmd S) :
    (Port ⊕ Unit) ⊕ S → Cmd ((Port ⊕ Unit) ⊕ S)
  | .inl (.inl .one) => .putA true (.inl (.inl .head))
  | .inl (.inl .head) => .read (fun v => match v with
      | some x => .inl (.inl (.save start x))
      | none => .inl (.inr ()))
  | .inl (.inl (.next c)) => .read (fun v => match v with
      | some x => .inl (.inl (.save c x))
      | none => .inr (s (ShapeTest.select c)))
  | .inl (.inl (.save c x)) => .putA x (.inl (.inl (.next (watch c x))))
  | .inl (.inr _) => .halt false
  | .inr q => lift (L q)

theorem delivered (s : Option Bool → S) {q : S}
    (r : Runs L q u a v tree) : Runs (reader s L) (.inr q) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [reader,h];rfl)
  | read h _ ih => exact .read (by rw [reader,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [reader,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [reader,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [reader,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [reader,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [reader,h];rfl) ih

theorem stream (s : Option Bool → S) (w : Bits) (c : Cursor)
    (r : Runs L (s (ShapeTest.select (w.foldl watch c))) [] (w.reverse++a) v tree) :
    Runs (reader s L) (.inl (.inl (.next c))) w a v (timed (2*w.length+1) tree) := by
  induction w generalizing a c with
  | nil => rw [timed_succ];exact .read rfl (delivered s r)
  | cons x w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,show 2*(w.length+1)+1=2*w.length+1+1+1 by omega,
      timed_succ,timed_succ]
    exact .read rfl (.putA rfl (ih (watch c x) r))

theorem stream_odd (s : Option Bool → S) (hn : Odd n) (big : 1 < n)
    (r : Runs L (s (quick n)) [] n.bits.reverse [] tree) :
    Runs (reader s L) (.inl (.inl .one)) n.bits.tail [] [] (timed (2*n.size) tree) := by
  have original := OddPlan.odd_bits (Nat.odd_iff.mp hn)
  have head : n.bits = true :: n.bits.tail := by rw [original];rfl
  have high := Nat.lt_size.mpr (show 2^1 ≤ n by omega)
  have len := Nat.size_eq_bits_len n
  unfold quick summary at r
  generalize hw : n.bits.tail = w at head r ⊢
  rw [head] at r len
  cases w with
  | nil => simp at len;omega
  | cons x w =>
    simp only [List.length_cons] at len
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [show 2*n.size=2*w.length+1+1+1+1 by omega,timed_succ,timed_succ,timed_succ]
    exact .putA rfl (.read rfl (.putA rfl (stream s w (watch start x) r)))


def jump (go : Bool → S) : Option Bool → Sieve S
  | none => .inl .init
  | some y => .inr (.inr (.inr (go y)))

theorem skip (go : Bool → S) (y : Bool) (r : Runs L (go y) u a v tree) :
    Runs (attach go L) (jump go (some y)) u a v tree := by
  apply Frame.swapped
  apply entering
  apply continue_engine
  apply leaving
  exact Frame.swapped r

def ticks (b j : ℕ) := if j=0 then 2*b else label b j

theorem launch (go : Bool → S) {y : Bool} (hn : Odd n) (big : 1 < n) (ready : Schedule n y j)
    (r : Runs L (go y) [] n.bits.reverse [] tree) :
    Runs (reader (jump go) (attach go L)) (.inl (.inl .one)) n.bits.tail [] []
      (timed (ticks n.size j) tree) := by
  rcases ready with ⟨rfl,quick⟩|⟨lo,goOn,run⟩
  · apply stream_odd _ hn big
    rw [quick]
    exact skip _ _ r
  · rw [ticks,ite_eq_right (by omega : j ≠ 0),label,timed_add]
    apply stream_odd _ hn big
    rw [goOn]
    exact run _ _ _ _ _ r

end BitRace.Replay.Composite.ShapeTest

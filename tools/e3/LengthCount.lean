import tools.e3.LengthEngine

/-! 把全一串压成二进制位长。借空出的栈位暂存进位，计入哨兵的写入与取回。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open BitRace.Focus.Sample

inductive Setup where
  | count | mark | carry | high | low | undo | zero
  | copy | move (x : Bool) | seal | pack | pad (x : Bool) | extra (x : Bool)
  | save (x : Bool) | head
  deriving Fintype

def setup (q : S) (L : S → Cmd S) : Setup ⊕ S → Cmd (Setup ⊕ S)
  | .inl .count => .getA (fun t => match t with
    | none => .inl .copy
    | some _ => .inl .mark)
  | .inl .mark => .putA false (.inl .carry)
  | .inl .carry => .getB (fun t => if t = some true then .inl .high else .inl .low)
  | .inl .high => .putA true (.inl .carry)
  | .inl .low => .putB true (.inl .undo)
  | .inl .undo => .getA (fun t => if t = some true then .inl .zero else .inl .count)
  | .inl .zero => .putB false (.inl .undo)
  | .inl .copy => .getB (fun t => match t with
    | none => .inl .seal
    | some x => .inl (.move x))
  | .inl (.move x) => .putA x (.inl .copy)
  | .inl .seal => .putB false (.inl .pack)
  | .inl .pack => .getA (fun t => match t with
    | none => .inr q
    | some x => .inl (.pad x))
  | .inl (.pad x) => .putB false (.inl (.extra x))
  | .inl (.extra x) => .putB false (.inl (.save x))
  | .inl (.save x) => .putB x (.inl .head)
  | .inl .head => .putB true (.inl .pack)
  | .inr s => mapped Sum.inr (L s)

variable {q : S}
abbrev unitStep (q : S) (L : S → Cmd S) (p : Setup) (a v : Bits)
    (p' : Setup) (a' v' : Bits) :=
  Step (setup q L) (.inl p) [] a v (.inl p') [] a' v'

theorem carrying (a v : Bits) :
    unitStep q L .carry a v .undo a (bump v) (2+4*trails v) := by
  induction v generalizing a with
  | nil =>
    intro t r
    exact .getB rfl (.putB rfl r)
  | cons x v ih =>
    cases x
    · intro t r
      exact .getB rfl (.putB rfl r)
    · rw [bump,trails,show 2+4*(trails v+1)=2+(2+4*trails v)+2 by omega]
      have f : unitStep q L .carry a (true::v) .carry (true::a) v 2 := by
        intro t r
        exact .getB rfl (.putA rfl r)
      refine Step.trans (f.trans (ih _)) ?_
      intro t r
      exact .getA rfl (.putB rfl r)

def countTime : ℕ → ℕ
  | 0 => 0
  | j+1 => countTime j + (5+4*trails j.bits)

theorem count_eq (j : ℕ) : countTime j + j = passes j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [countTime,passes];omega

theorem count_step (j : ℕ) (a : Bits) :
    unitStep q L .count (List.replicate j true ++ a) [] .count a j.bits (countTime j) := by
  induction j generalizing a with
  | zero => intro t r;exact r
  | succ j ih =>
    rw [List.replicate_succ',List.append_assoc,List.singleton_append,countTime]
    refine Step.trans (ih _) ?_
    rw [← bump_bits,show 5+4*trails j.bits=2+(2+4*trails j.bits)+1 by omega]
    have f : unitStep q L .count (true::a) j.bits .carry (false::a) j.bits 2 := by
      intro t r
      exact .getA rfl (.putA rfl r)
    refine Step.trans (f.trans (carrying _ _)) ?_
    intro t r
    exact .getA rfl r

end BitRace.Replay.Composite.LengthGate

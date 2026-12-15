import BitRace.Replay.StretchRun
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-! A finite-control prelude to any existing replay continuation. -/
namespace BitRace.PowerClass.Stretch
open Replay

noncomputable section
local instance (m : ℕ) : Fintype (Buffer m) := (List.finite_length_le Bool m).fintype
local instance (m : ℕ) : Fintype (Column m) := (List.finite_length_eq Bool m).fintype
deriving instance Fintype for PC
end

variable {Q S : Type} {u m : ℕ} {P : S → Cmd S} {x a b : Bits} {tree : Tree}

abbrev Addr (Q : Type) (u m : ℕ) (S : Type) := PC Q u m ⊕ S

theorem finite [Fintype Q] [Fintype S] : Nonempty (Fintype (Addr Q u m S)) :=
  ⟨inferInstance⟩

def embed {T : Type} (j : S → T) : Cmd S → Cmd T
  | .halt v => .halt v
  | .read k => .read (j ∘ k)
  | .toss k => .toss (j ∘ k)
  | .putA v q => .putA v (j q)
  | .putB v q => .putB v (j q)
  | .getA k => .getA (j ∘ k)
  | .getB k => .getB (j ∘ k)

def machine (f : Map Q u m) (go : Q → S) (L : S → Cmd S) :
    Addr Q u m S → Cmd (Addr Q u m S)
  | .inl t => code f Sum.inl (Sum.inr ∘ go) t
  | .inr s => embed Sum.inr (L s)

theorem linked (f : Map Q u m) (go : Q → S) (L : S → Cmd S) :
    Linked (machine f go L) f Sum.inl (Sum.inr ∘ go) := fun _ => rfl

theorem resume (f : Map Q u m) (go : Q → S) {s : S}
    (r : Runs P s x a b tree) : Runs (machine f go P) (.inr s) x a b tree := by
  induction r with
  | halt h => exact .halt (by rw [machine,h];rfl)
  | read h _ ih => exact .read (by rw [machine,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [machine,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [machine,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [machine,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [machine,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [machine,h];rfl) ih

theorem execute (f : Map Q u m) (go : Q → S) (q : Q) (cs : List (Column u))
    (r : Runs P (go (expand f q cs).1) x
      (stack ((expand f q cs).2 ++ padding f cs.length) a) b tree) :
    Runs (machine f go P) (.inl (.entry q)) x (stack cs a) b
      (timed (price u m cs.length) tree) :=
  run (linked f go P) cs (resume f go r)

theorem first_cost : price 81921 950293 9 = 36848694 := by decide +kernel

end BitRace.PowerClass.Stretch

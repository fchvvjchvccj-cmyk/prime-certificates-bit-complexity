import tools.e3.LengthCount

/-! 复制、列装载和从计数器到试除引擎的交接，全程不读取随机带。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open BitRace.Focus.Sample
variable {q : S}

theorem copying (a v : Bits) :
    unitStep q L .copy a v .pack (v.reverse ++ a) [false] (2*v.length+2) := by
  induction v generalizing a with
  | nil =>
    intro t r
    exact .getB rfl (.putB rfl r)
  | cons x v ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(v.length+1)+2=2+(2*v.length+2) by omega]
    have f : unitStep q L .copy a (x::v) .copy (x::a) v 2 := by
      intro t r
      exact .getB rfl (.putA rfl r)
    exact f.trans (ih _)

theorem packing (a v : Bits)
    (run : Runs L q [] [] (layout (a.reverse.map (fun x => cell x false false)) ++ v) tree) :
    Runs (setup q L) (.inl .pack) [] a v (timed (5*a.length+1) tree) := by
  induction a generalizing v with
  | nil =>
    rw [timed_succ]
    exact .getA rfl (reroute (L:=L) (setup q L) Sum.inr (fun _ => rfl) run)
  | cons x a ih =>
    rw [List.reverse_cons,List.map_append,layout_append,List.append_assoc] at run
    rw [List.length_cons,show 5*(a.length+1)+1=5*a.length+1+1+1+1+1+1 by omega]
    iterate 5 rw [timed_succ]
    exact .getA rfl (.putB rfl (.putB rfl (.putB rfl (.putB rfl (ih _ run)))))

def loading (b : ℕ) := countTime b + 7*b.size + 4

theorem prepared (b : ℕ)
    (run : Runs L q [] [] (stack (rows b.size b 0 0) []) tree) :
    Runs (setup q L) (.inl .count) [] (List.replicate b true) [] (timed (loading b) tree) := by
  have f := count_step (q:=q) (L:=L) b []
  rw [List.append_nil] at f
  have g : unitStep q L .count [] b.bits .copy [] b.bits 1 := by
    intro t r
    exact .getA rfl r
  have e := (f.trans g).trans (copying _ _)
  rw [List.append_nil] at e
  rw [show loading b = countTime b+1+(2*b.bits.length+2)+(5*b.bits.reverse.length+1) by
    simp [loading,Nat.size_eq_bits_len];omega,timed_add]
  apply e
  apply packing
  rw [List.reverse_reverse,← initial]
  exact run

end BitRace.Replay.Composite.LengthGate

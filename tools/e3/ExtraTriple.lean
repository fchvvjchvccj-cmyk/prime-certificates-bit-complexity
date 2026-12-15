import tools.e3.ShapeJoint

/-! 已知恰好三项时，等距测试可以只检查两段是否相等。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch
variable {g' : ℕ}

def forceState : State := (false,.fixed false)
def forcedSieve (go : Bool → S) (L : S → Cmd S) : Sieve S → Cmd (Sieve S) :=
  Frame.mirror (loader (.inl (forceState,.enter false start)) (engine back (unload go (Frame.mirror L))))


theorem force_run (go : Bool → S) {y : Bool} (p : TracePath forceState xs y j) (w : Bits)
    (shape : tape xs = cells w) (r : Runs L (go y) u (true::w).reverse v tree) :
    Runs (forcedSieve go L) (.inl .init) u (true::w).reverse v
      (timed (Stride.bill (w.length+1) j) tree) := by
  have len : (tape xs).length = w.length := by simp [shape,cells]
  have price : Stride.bill (w.length+1) j =
      4*w.length+3+(j*cost 2 (tape xs).length + (4*w.length+2)) := by
    rw [len];unfold Stride.bill;simp;omega
  rw [price,timed_add,timed_add (j*cost 2 (tape xs).length)]
  apply Frame.swapped
  apply load
  rw [← shape]
  apply execute_path back p
  rw [show 4*w.length+2=4*w.length+1+1 by omega,timed_succ]
  refine .putB rfl ?_
  have endEq : erase (tape ((reduce 0)^[j] xs)) = cells w := by
    rw [(clean_size j xs).2,shape]
    simp [erase,cells,Function.comp_def,col]
  apply restore_tail go y w _ endEq
  rw [← List.reverse_cons]
  exact Frame.swapped r


theorem same_gaps (a b : ℕ) :
    goal forceState [a,b] 2 ↔ a=b := by
  rw [goal,closed,expand]
  simp [forceState,allow]
  tauto

theorem size_two (a b : ℕ) : (raw [a,b]).size = a+b+3 := by
  rw [← Nat.size_eq_bits_len,(binary _).2]
  simp;omega

theorem forced_path (a b : ℕ) :
    ∃ y j, (y=true ↔ a=b) ∧ 0 < j ∧ j ≤ rounds (raw [a,b]).size ∧
      TracePath forceState (seedRows [a,b]) y j := by
  let n := raw [a,b]
  let d := (n.size.size-1)/8
  have large : n.size < Rad^(d+1) := by
    rw [show Rad=2^8 from rfl,← pow_mul]
    exact (Nat.lt_size_self n.size).trans_le (Nat.pow_le_pow_right (by decide) (by unfold d;omega))
  have he : n.size = a+b+3 := size_two a b
  have cap (k : ℕ) (hk : k ∈ lens (seedRows [a,b])) : k < Rad^(d+1) := by
    rw [(rows_eq _).2.2.1] at hk
    simp at hk
    omega
  obtain ⟨y,j,p,pos,le,eq⟩ := find_path d _ forceState (by simp [seedRows]) cap
  rw [(rows_eq _).2.2.1,(rows_eq _).2.2.2] at eq
  exact ⟨y,j,eq.trans (same_gaps a b),pos,le,p⟩

theorem checked (a b : ℕ) :
    let n := raw [a,b]
    ∃ y j, (y=true ↔ a=b) ∧ 0 < j ∧ j ≤ rounds n.size ∧
      ∀ {S : Type} (go : Bool → S) (L : S → Cmd S) (v : Bits) (tree : Tree),
        Runs L (go y) [] n.bits.reverse v tree →
        Runs (forcedSieve go L) (.inl .init) [] n.bits.reverse v (timed (Stride.bill n.size j) tree) := by
  intro n
  obtain ⟨y,j,e,pos,le,p⟩ := forced_path a b
  refine ⟨y,j,e,pos,le,?_⟩
  intro S go L v tr r
  have head : n.bits = true :: n.bits.tail := by unfold n;rw [(binary _).2];rfl
  have len : n.bits.tail.length+1 = n.size := by
    exact (congrArg List.length head.symm).trans (Nat.size_eq_bits_len _)
  have imp := force_run go p n.bits.tail (u:=[]) (v:=v) (tree:=tr) (L:=L) (rows_eq _).1
  rw [len,← head] at imp
  exact imp r

end BitRace.Replay.Composite.ShapeTest

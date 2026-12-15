import BitRace.Replay.LogShift

/-! 行内发币。两个子树都须由同一后继程序实现，底部的旧选择不移动。 -/

namespace BitRace.Focus.Sample
open Replay EF.Criterion.Sweep

variable {C : ℕ} {S : Type} {L : S → Cmd S} {q : S}
  {a b u : Bits} {tree : Tree}
variable {W : Bits → ℕ} {A : Bits → Bool} {d t : ℕ}

theorem coins (i : ℕ) (hi : i < 2*C+1)
    (h : ∀ z : Bits, z.length=i → Draw (table C L q) (.inl .row) [] a
      (z.reverse++b) d t (fun x => W (z++x)) (fun x => A (z++x))) :
    Draw (table C L q) (.inl (go ⟨i,hi⟩)) [] a b (d+i) (2*i+t) W A := by
  induction i generalizing W A b with
  | zero =>
    rw [Nat.mul_zero,zero_add]
    exact h [] rfl
  | succ i ih =>
    rw [show 2*(i+1)+t=2+(2*i+t) by omega,← Nat.add_assoc]
    refine Draw.coin (j := fun v => .inl (.save ⟨i+1,hi⟩ v))
      (q' := .inl (go ⟨i,by omega⟩)) rfl (by intro v;rfl) ?_
    intro v
    apply ih (by omega)
    intro z len
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]
      using h (v::z) (by simp [len])

def Finish (L : S → Cmd S) (q : S) (a b : Bits) (d : ℕ)
    (W : Bits → ℕ) (A : Bits → Bool) : Prop :=
  ∀ z : Bits, z.length=d →
    Runs L q [] a (true::(z.reverse++b)) (TwoTests.ticks (W z) (A z))

theorem Finish.extend (h : Finish L q a b (d+t) W A)
    (z : Bits) (len : z.length=t) :
    Finish L q a (z.reverse++b) d (fun x => W (z++x)) (fun x => A (z++x)) := by
  intro x hx
  simpa only [List.reverse_append,List.append_assoc] using h (z++x) (by simp [len,hx,add_comm])

theorem close (C : ℕ) (h : Finish L q a b 1 W A) :
    Draw (table C L q) (.inl .row) [] (top 0 0 a) b 1 10 W A := by
  have f : Skip C L q .row [] (top 0 0 a) b .extra [] a b 6 := by
    refine (endRow (C := C) (L := L) (q := q) 0 a b).trans (t := 1) ?_
    intro t r
    exact .getA rfl r
  refine f.draw (t := 4) ?_
  refine Draw.coin (j := fun v => .inl (.lastBit v)) (q' := .inl .close)
    (d := 0) (t := 2) rfl (by intro v;rfl) ?_
  intro v
  have g : Step (table C L q) (.inl .close) [] a (v::b) (.inr q) [] a (true::v::b) 1 := by
    intro t r
    exact .putB rfl r
  refine g.draw (t := 1) ?_
  apply Draw.finish
  exact resume C q (h [v] rfl)

end BitRace.Focus.Sample

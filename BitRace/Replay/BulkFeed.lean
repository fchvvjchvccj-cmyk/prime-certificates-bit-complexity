import BitRace.Replay.BulkFan

/-! A single paid pass converts the completed product to h
comparison strips. The selector mark becomes the cancellation
counter for the next pass. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep Shift.Cyclic Shift.Packed Replay
variable {h K N R : ℕ} [NeZero h] {S : Type} {a b u : Bits} {tree : Tree}

abbrev Bank (h K : ℕ) (S : Type) := Place h K ⊕ (PC Unit (width h K) ⊕ S)

noncomputable def front (e : Code h K) (j : ZMod h) (q : S) (P : S → Cmd S) :=
  Parallel.program e (.inl (.enter false ()))
    (Frame.Watch.table (act (layout e j)) (fun _ => q) P)

def View (e : Code h K) (s : Cell K ≃ Column (span K))
    (cs : List (Column (width h K))) (N : ℕ) (t : Vector h) (y n m : ℕ) :=
  ∀ i, cs.map (view e s i) = strip s N (t i) y n m

theorem prepare (e : Code h K) (s : Cell K ≃ Column (span K)) (x y : Vector h) (n : ℕ)
    (j : ZMod h) {q : S} {P : S → Cmd S}
    (pos : 0 < R) (le : R ≤ N) (fits : ∀ i, x i < (2^K)^R)
    (r : ∀ cs, View e s cs N (cyc x y) (cyc x y j) n (2^R) →
      Runs P q u (stack cs a) b tree) :
    Runs (front e j q P) (.inl (.enter false (init h K))) u
      (stack (rows e N x y (fun _ => 0) n 1 (2^(N-R))) a) b
      (timed (price h K N (R+1)) tree) := by
  let cs := rows e N x (shift K R y) (cyc x y) n (2^R) (2^N)
  have go := move e j cs (r _ (fun i => arrangement e s j i N x (shift K R y)
    (cyc x y) n (2^R) (2^N)))
  rw [show cs.length=N from length e _ _ _ _ _ _ _] at go
  have run := multiply e x y n pos le fits go
  rw [← timed_add,show price h K N R+cost (width h K) N=price h K N (R+1) by
    unfold price;rw [add_mul,one_mul]] at run
  exact run

theorem small_price :
    price 13 16384 12 9=283122468 ∧
    price 17 16384 12 9=368058852 ∧
    price 19 16384 12 9=410527044 := by decide +kernel

end BitRace.PowerClass.Parallel

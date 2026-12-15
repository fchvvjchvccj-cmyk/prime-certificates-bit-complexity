import BitRace.Replay.CancelTrial

/-! Apply the clock directly to unequal-width slots. There is
no one-block quotient hypothesis. The caller supplies the two
selected slots and n as an aligned strip. -/
namespace BitRace.PowerClass.Degree.Projective.Cancel
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit Shift.Cyclic Replay Shift.Packed
variable {K N w A B h n : ℕ} [NeZero h] {S : Type}
  {a b u : Bits} {tree : Tree}

theorem slots (e : Lane K ≃ Column (MulDigit.width K)) (s : Cell K ≃ Column (span K))
    {P : S → Cmd S} (go : Bool → S) (hk : 0<K) (odd : Odd n)
    (f g : ZMod h → ℕ) (sx : ∀ i, f i ≤ 2*2^A) (sy : ∀ i, g i ≤ 2*2^B)
    (lim : size h A B ≤ w) (high : n.size < w) (fit : w ≤ K*N)
    (i j : ZMod h)
    (r : Runs P (go (decide (cyc f g i%n=cyc f g j%n))) u
      (stack (strip s N (value K n (cyc f g j) (cyc f g i) (N-n.size/K))
        (cyc f g j) n 0) a) b tree) :
    Runs (machine e s go P) (.inl (.enter false (Mont.initial K))) u
      (stack (strip s N (cyc f g i) (cyc f g j) n (2^(n.size/K))) a) b
      (timed (bill K N (N-n.size/K)) tree) := by
  obtain ⟨steps,budget,width⟩ := place hk fit high
  obtain ⟨low,room,sn,left,right⟩ := distances odd.pos width high fit
    (range f g sx sy lim i) (range f g sx sy lim j)
  have trace := Cancel.compare e s go hk odd low room sn budget steps left right r
  have index : N-(N-n.size/K)=n.size/K :=
    Nat.sub_sub_self (by omega)
  rwa [index] at trace

theorem flag_price (K N L : ℕ) :
    bill K N L = L*Sweep.cost (span K) N + Sweep.cost (span K) N := by
  unfold bill cost span
  ring

end BitRace.PowerClass.Degree.Projective.Cancel

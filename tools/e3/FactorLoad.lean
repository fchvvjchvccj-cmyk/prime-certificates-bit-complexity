import tools.e3.FactorCount

/-! 计数与装载费用精确到指令。清理和放行在模数循环结束后另计。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open BitRace.Focus.Sample
variable {q : S}

def countTime : ℕ → ℕ
  | 0 => 0
  | j+1 => countTime j + (3+fee j.bits)

theorem count_eq (b : ℕ) : countTime b + 14*b.bits.count true = 29*b + 12*b.size := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have h := fee_eq b.bits
    have e := trails_count b.bits
    rw [bump_bits,Nat.size_eq_bits_len,Nat.size_eq_bits_len] at h
    rw [bump_bits] at e
    rw [countTime]
    omega

theorem counting (j : ℕ) (a : Bits) :
    unitStep q L .count (List.replicate j true ++ a) (memory [] 1)
      .count a (memory j.bits 1) (countTime j) := by
  induction j generalizing a with
  | zero => intro t r;exact r
  | succ j ih =>
    rw [List.replicate_succ',List.append_assoc,List.singleton_append,countTime]
    refine Step.trans (ih _) ?_
    rw [← bump_bits,show 3+fee j.bits=2+fee j.bits+1 by omega]
    have f : unitStep q L .count (true::a) (memory j.bits 1) .take (false::a)
        (memory j.bits 1) 2 := by
      intro t r
      exact .getA rfl (.putA rfl r)
    refine Step.trans (f.trans (carrying _ _ 0)) ?_
    intro t r
    exact .getA rfl r

theorem prepared (b : ℕ) (run : Runs L q [] [] (stack (startRows b) []) tree) :
    Runs (loader q L) (.inl .init) [] (List.replicate b true) []
      (timed (countTime b+8) tree) := by
  have entry : unitStep q L .init (List.replicate b true) [] .count
      (List.replicate b true) (memory [] 1) 7 := by
    intro t r
    exact .putB rfl (writing 4 _ _ r)
  have h := counting (q:=q) (L:=L) b []
  rw [List.append_nil,input_stack] at h
  rw [show countTime b+8=7+countTime b+1 by omega,timed_add]
  apply entry.trans h
  exact .getA rfl (reroute (L:=L) (loader q L) Sum.inr (fun _ => rfl) run)

end BitRace.Replay.Composite.FactorGate

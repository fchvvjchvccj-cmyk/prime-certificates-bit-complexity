import tools.e3.LengthLoad

/-! 合数指数在读证前拒绝。素数指数交还全一串，继续同一个后端。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

abbrev Trial (S : Type) := Setup ⊕ Engine (Unit ⊕ S)
def test (J : Ternary.Tail S) : Trial S → Cmd (Trial S) :=
  setup (enter (.inl boot)) (Frame.mirror
    (engine (Ternary.choose J.q) (Frame.mirror (Ternary.forward J.P))))

def price (b i j : ℕ) := loading b + (j*cost 3 b.size + i + (4*b.size+2))

theorem affordable (hi : i ≤ b) (hj : j ≤ b*(b.size+2)) :
    2*b+price b i j+3 ≤ bound b := by
  have := count_eq b
  have := Focus.Sample.passes_exact b
  have := Nat.mul_le_mul_right (cost 3 b.size) hj
  unfold bound price loading
  omega

theorem tested (J : Ternary.Tail S) (h : 1 < b) :
    ∃ y i j, valid b y i ∧ j ≤ b*(b.size+2) ∧
      Runs (test J) (.inl .count) [] (ones b).bits.reverse []
        (timed (price b i j) (Ternary.outcome J (ones b) y)) := by
  obtain ⟨y,i,j,p,ok,le⟩ := bounded h
  refine ⟨y,i,j,ok,le,?_⟩
  rw [all_bits,List.reverse_replicate,price,timed_add]
  apply prepared
  apply Frame.swapped
  apply execute _ p (Nat.size_le.mp le_rfl)
  apply Frame.swapped
  cases y
  · rw [ok.2.2 rfl]
    have big := Nat.lt_size.mp (show 1 < (ones b).size by rw [size_ones];omega)
    have a := Ternary.keep (J.run (ones b) (odd_ones (by omega)) (by omega))
    rw [all_bits,List.reverse_replicate] at a
    exact a
  · exact .halt rfl

end BitRace.Replay.Composite.LengthGate

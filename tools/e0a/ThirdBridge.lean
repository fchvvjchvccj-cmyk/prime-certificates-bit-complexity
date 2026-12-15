import BitRace.Replay.NormThirdCounter
import ThirdCredit

/-! 假设分段正确，将计数器检查直接接到有效包列表。 -/
namespace BitRace.NormOrbit.Third
open OrbitEnd.Credit

theorem counted {n : ℕ} {w : List Count.Lane} (h : n.bits=Count.layout w) :
    12*Count.bill n.size w ≤ 37*n.size+24 ∧
    (Count.Same (Count.store w) →
      Good n 9 packets ∧ total packets = 21 ∧
      ∀ L, Good n 9 L → (∀ a ∈ L, Index.Limited n 2 a.h) → total L ≤ 21) := by
  have s := Count.spaced h
  refine ⟨Count.price _ (by omega),?_⟩
  intro ok
  obtain ⟨e,_⟩ := Count.accepted h ok
  rw [e]
  have opt := optimal (w.count 0)
  exact ⟨opt.1,scores.2,fun L v l => (opt.2.2 L v l).trans scores.2.le⟩

end BitRace.NormOrbit.Third

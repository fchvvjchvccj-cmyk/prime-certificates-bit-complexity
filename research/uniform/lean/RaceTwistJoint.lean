import RaceTwistOrbit

/-! 联合降阶判据和非法特征回归。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Twist
open PlusTrace
variable {R : Type} [CommRing R]

theorem sameProduct {a : R} {H : ℕ} (s : Finset ℕ) (two : IsUnit (2:R))
    (top : V a H=2) (ok : ∀ d ∈ s, ∃ j, H=d*(2*j+1)) :
    LucasIdeal.Same (∏ d ∈ s, (V (V a 2) d-2)) (∏ d ∈ s, (V a d-2)) := by
  apply LucasIdeal.joint
  intro d hd
  obtain ⟨j,h⟩ := ok d hd
  rw [h] at top
  exact (preserve two top).2

theorem small : check (1 : ZMod 7) 0=0 ∧ check (1 : ZMod 13) 0=0 ∧
    check (172 : ZMod 2197) 0=0 ∧ check (40 : ZMod 1651) 0=0 ∧
    check (280 : ZMod 13201) 0=0 ∧ check (31 : ZMod 97) 0=0 := by decide +kernel

theorem evenQuotient : V (-2 : ZMod 5) 2=2 ∧ V (-2 : ZMod 5) 1≠2 ∧
    V (V (-2 : ZMod 5) 2) 1=2 := by decide +kernel

theorem splitZero : (13509:ZMod 14299)≠0 ∧ (11403:ZMod 14299)≠0 ∧
    (13509:ZMod 14299)*11403=0 := by decide +kernel

end BitRace.OrbitEnd.Joint.SumGate.Twist

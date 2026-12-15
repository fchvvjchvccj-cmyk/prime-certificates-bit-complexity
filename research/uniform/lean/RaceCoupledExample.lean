import RaceCoupledWindow

namespace BitRace.Coupled

set_option maxRecDepth 4096 in
theorem example3583 : Nat.Prime 3583 := by
  apply large (s:=7) (k:=0) (by decide) _ (by decide) (by decide)
  exact lift (by decide) (by decide) (by decide) (by decide) 1 (by decide +kernel)

theorem nilpotent :
    gate (5 : ZMod 125) 0 4=0 ∧ ((5:ZMod 125)^2-3*0^2)≠0 ∧
    ((5:ZMod 125)^2-3*0^2)^4=0 := by decide +kernel

end BitRace.Coupled

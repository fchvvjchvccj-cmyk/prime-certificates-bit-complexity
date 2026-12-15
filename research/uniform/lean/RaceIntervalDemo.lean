import RaceIntervalCut

namespace BitRace.Interval
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

/-- 余标签 11 小于截断界 17，仍能排除全部短阶商。 -/
theorem demo : Nat.Prime 66067 := by
  have h : (3:ZMod 66067)^(66067-1:ℕ)=1 := by decide +kernel
  apply certificate (A:=21) (C:=3146) (by decide) (by decide) (by decide) [3,7] _ _ 3 3 h h
  · decide +kernel
  · intro p pr dv
    rw [show 21=3*7 by decide] at dv
    rcases pr.dvd_mul.mp dv with g|g
    · simp [(Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp g]
    · simp [(Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 7)).mp g]
  · simp

end BitRace.Interval

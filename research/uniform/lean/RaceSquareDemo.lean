import RaceSquareSeal

namespace BitRace.Square
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

/-- 小端系数落在给定的绝对值区间内。此例第一位已不相容。 -/
theorem empty : Clean 907211 32 := by
  intro w b c h d _ ht hw _ _ _ eq
  rw [abs_le] at hw
  norm_num at eq ht
  have k : (907211:ℤ)=w+32*(b+32*c+1024*h+32768*d) := by linarith
  generalize b+32*c+1024*h+32768*d=z at k
  omega

/-- 两侧二部只有 2 和 4。辅助块只交付二幂根。 -/
theorem demo : Nat.Prime 907211 := by
  apply scalar (A:=257) (B:=353) (h:=4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) 136 294 (by decide) (by decide)
    1024 _ _ empty
  · rw [pow_mul]
    decide +kernel
  · decide +kernel

end BitRace.Square

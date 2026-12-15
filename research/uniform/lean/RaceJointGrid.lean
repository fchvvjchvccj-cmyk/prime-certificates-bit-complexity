import RaceJointRetry

/-! 两个各四位的种子域。记录完整联合命中数，重试的算术均值单独计算。 -/
namespace BitRace.OrbitEnd.Joint
open Credit

def G := Finset.Icc 2 17
def S := Finset.Icc 3 18

set_option maxRecDepth 16000 in
theorem leftHits : (xs blank exampleN G).card=2 := by decide +kernel

set_option maxRecDepth 16000 in
theorem rightHits : (ys blank exampleN S).card=6 := by decide +kernel

theorem jointHits : (G ×ˢ S).card=256 ∧
    ((G ×ˢ S).filter fun z => (issue blank exampleN z.1 z.2).run exampleN).card=12 := by
  constructor
  · rw [Finset.card_product];decide +kernel
  · rw [grid (w:=blank) (n:=exampleN) largePrime (by decide +kernel) (by decide +kernel),
      Finset.card_product,leftHits,rightHits]

theorem retryMean (A B : ℚ) (a : 0<A) (b : 0<B) :
    (16*A/2+16*B/6 < 256*(A+B)/12) ∧
    (16*A/2+16*B/6 = 8*A+8*B/3) := by
  constructor
  · linarith
  · ring

end BitRace.OrbitEnd.Joint

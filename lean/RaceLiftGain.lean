import RaceLiftReplay

/-! 窗口取满足门槛的最小二幂。每个已提升的三因子至少省两位窗口指数，
    直到窗口收缩到单项。 -/
namespace BitRace.PlusTrace.Lift
open Band

theorem span_le (e u h : ℕ) : span e u ≤ 2^h ↔ u < (2^e*2^h)^2 := by
  rw [span,Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ)),← pow_add,← pow_mul,← Nat.size_le]
  omega

theorem width_le (s r w h : ℕ) :
    width s r w ≤ 2^h ↔ w < (scale s r*2^h)^2 := by
  rw [width,span_le,Nat.div_lt_iff_lt_mul (by positivity),Nat.div_lt_iff_lt_mul (by positivity),
    scale,show (2^(s+2)*2^h)^2*3^(r+1)*3^(r+1) = (2^(s+2)*3^(r+1)*2^h)^2 by ring]

theorem gain (s r w h : ℕ) (bound : span (s+2) (3^(r+1)*w) ≤ 2^(h+2*(r+1))) :
    width s r w ≤ 2^h := by
  rw [span_le] at bound
  rw [width_le]
  apply Nat.lt_of_mul_lt_mul_left (a := 3^(r+1))
  apply bound.trans_le
  have hq : ((2:ℕ)^(2*(r+1)))^2 ≤ (3^(r+1))^3 := by
    rw [pow_mul,← pow_mul,mul_comm (r+1),pow_mul,← pow_mul 3,mul_comm (r+1),pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  unfold scale
  rw [pow_add 2 h]
  convert Nat.mul_le_mul_left ((2^(s+2)*2^h)^2) hq using 1 <;> ring

theorem saving (s r w : ℕ) :
    width s r w = 1 ∨ 4^(r+1)*width s r w ≤ span (s+2) (3^(r+1)*w) := by
  let m := ((3^(r+1)*w).size-2*(s+2)+1)/2
  have he : span (s+2) (3^(r+1)*w)=2^m := rfl
  by_cases h : m ≤ 2*(r+1)
  · left
    have ht := gain s r w 0 (by rw [he,zero_add];exact Nat.pow_le_pow_right (by decide) h)
    rw [pow_zero] at ht
    have := widthPos s r w
    omega
  · right
    have ht := gain s r w (m-2*(r+1)) (by rw [he,Nat.sub_add_cancel (by omega : 2*(r+1) ≤ m)])
    rw [he,show (4:ℕ)=2^2 by decide,← pow_mul]
    exact (Nat.mul_le_mul_left _ ht).trans (by rw [← pow_add,Nat.add_sub_of_le (by omega : 2*(r+1) ≤ m)])

end BitRace.PlusTrace.Lift

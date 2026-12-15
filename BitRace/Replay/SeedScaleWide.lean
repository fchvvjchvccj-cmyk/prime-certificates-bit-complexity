import BitRace.SeedRace

/-! A two-ninths seed exponent with explicit additive terms. -/
namespace BitRace.ShortSeeds.Fiber

def bits (b : ℕ) := 2*(Offset.third b+b.size+5)/3+1
def depth (b : ℕ) := Offset.third b+b.size+1-bits b
def reach (b : ℕ) := 2^depth b
def cutoff (b : ℕ) := 2^bits b

variable {b n : ℕ}

theorem digits (hb : 2048 ≤ b) :
    2*b.size < bits b ∧ bits b ≤ Offset.third b ∧
    2*(depth b+4) < bits b ∧ 153+8*Offset.third b < 14*bits b ∧
    2*b < 9*bits b ∧ 9*bits b ≤ 2*b+6*b.size+43 := by
  have := AffineBox.log_small _ hb
  unfold depth bits Offset.third
  omega

theorem smaller (hb : 2048 ≤ b) : cutoff b < limit b := by
  have := AffineBox.log_small _ hb
  apply Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
  unfold bits Offset.third ShortSeeds.digits
  omega

theorem parameters (hb : 2048 ≤ b) :
    cutoff b ≤ Offset.width b ∧ 2 ≤ cutoff b ∧
    2^153 * Offset.width b ^ 8 < cutoff b ^ 14 ∧
    1 ≤ slack b ∧ slack b^2 < cutoff b ∧
    (3*(2*reach b+1))^(2*slack b) ≤ cutoff b^(slack b-1) ∧
    slack b^2 * Offset.width b^2 < (cutoff b*reach b)^2 := by
  obtain ⟨low,hi,room,cap,_,_⟩ := digits hb
  have big : b < slack b := Nat.lt_size_self b
  refine ⟨Nat.pow_le_pow_right (by decide) hi,?_,?_,by omega,?_,?_,?_⟩
  · exact (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [cutoff,Offset.width,← pow_mul,← pow_mul,← pow_add,mul_comm (Offset.third b) 8,
      mul_comm (bits b) 14]
    exact Nat.pow_lt_pow_right (by decide) cap
  · rw [slack,cutoff,← pow_mul,mul_comm b.size]
    exact Nat.pow_lt_pow_right (by decide) low
  · have lin : (depth b+4)*(2*slack b) ≤ bits b*(slack b-1) := by
      have step := Nat.mul_le_mul_right (slack b)
        (show (depth b+4)*2+1 ≤ bits b by omega)
      rw [add_mul,one_mul] at step
      rw [Nat.mul_sub,mul_one,← mul_assoc]
      have ht : Offset.third b ≤ b := by unfold Offset.third;omega
      omega
    have up : 3*(2*reach b+1) ≤ 2^(depth b+4) := by
      rw [reach,pow_add]
      have : 0 < 2^depth b := by positivity
      omega
    refine (Nat.pow_le_pow_left up (2*slack b)).trans ?_
    rw [cutoff,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) lin
  · rw [← mul_pow,slack,cutoff,Offset.width,reach,← pow_add,← pow_add,← pow_mul,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by unfold depth;omega)

end BitRace.ShortSeeds.Fiber

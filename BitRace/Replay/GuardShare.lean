import BitRace.Replay.Unrolled
namespace BitRace.Marked.MontGuard
open EF.Criterion EF.Criterion.Sweep EF.Criterion.Mont

def total (K N : ℕ) := 5 * stepCost K N + cost (wide K) N

theorem total_eq (K N : ℕ) : total K N = (5*N+6)*((20*K+8)*N+4) := by
  unfold total stepCost wide cost
  ring

theorem circuit_share {K b : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    64 * total K (limbs b K) ≤ b^2 := by
  obtain ⟨hn,_,up⟩ := layout hk hb
  let N := limbs b K
  have n8 : 8 ≤ N := hn
  have up' : 4*(K*N) ≤ 5*b := up
  have bound : cost (wide K) N ≤ 4*K*N^2 := by
    unfold cost wide
    have h1 : K*(8*N) ≤ K*N^2 := Nat.mul_le_mul_left K (by nlinarith)
    have h2 := Nat.mul_le_mul_right N hk
    nlinarith
  have had : total K N ≤ 125*K*N^2 := by
    have h := action_bound hk n8
    rw [calls_thirteen,clock,action] at h
    unfold total stepCost
    nlinarith
  have h := Nat.pow_le_pow_left up' 2
  rw [mul_pow,mul_pow 5,mul_pow K] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K by omega)
  have charge := Nat.mul_le_mul_left K had
  have more := Nat.mul_le_mul_right (b^2) hk
  change K * (64 * total K N) ≤ K * b^2
  nlinarith only [h,charge,more,Nat.zero_le (b^2)]

end BitRace.Marked.MontGuard

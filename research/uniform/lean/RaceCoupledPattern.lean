import RaceCoupledTail

/-! 取 9/16 密度的随机位。周期整除列宽，跨列不用额外索引。 -/
namespace BitRace.Replay.Composite.Clock.Seeded

def pattern (i : ℕ) := decide (16 ≤ (9*i+6)%16 + 9)

theorem exactCount (i t : ℕ) (h : i<16384) :
    count pattern i t + (9*i+6)/16 = (9*(i+t)+6)/16 := by
  induction t generalizing i with
  | zero => simp [count]
  | succ t ih =>
    rw [count]
    by_cases e : i+1<16384
    · rw [ite_eq_left e,show i+(t+1)=i+1+t by omega]
      have := ih (i+1) e
      simp only [pattern,decide_eq_true_eq]
      split <;> omega
    · rw [ite_eq_right e]
      have := ih 0 (by decide)
      simp only [pattern,decide_eq_true_eq]
      split <;> omega

theorem short (b : ℕ) : count pattern 1 b=(9*b+15)/16 := by
  have := exactCount 1 b (by decide)
  omega

theorem inputCost (b : ℕ) :
    charge pattern 1 b = extra b + 2*((9*b+15)/16) := by
  rw [charge,bill,short,extra,setup,show (1+b)/16384+1=ForceLoop.cols b by unfold ForceLoop.cols;omega]
  omega
#print axioms exactCount
#print axioms short
#print axioms inputCost
end BitRace.Replay.Composite.Clock.Seeded

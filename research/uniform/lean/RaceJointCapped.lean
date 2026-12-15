import RaceJointGrid

/-! 有限轮、左侧命中后才运行右侧。每次抽样使用独立种子。
    这里计算概率和费用的有理数递推，不把它当成已编译的随机机。 -/
namespace BitRace.OrbitEnd.Joint

def chance (p : ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => p+(1-p)*chance p k

def attempts (p : ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => 1+(1-p)*attempts p k

theorem paid (p : ℚ) (k : ℕ) : chance p k=p*attempts p k := by
  induction k with
  | zero => simp [chance,attempts]
  | succ k ih => rw [chance,attempts,ih];ring

theorem finiteChance (p : ℚ) (k : ℕ) : chance p k=1-(1-p)^k := by
  induction k with
  | zero => simp [chance]
  | succ k ih => rw [chance,ih,pow_succ];ring

def rate (k m : ℕ) := chance (2/16) k*chance (6/16) m

def mean (k m : ℕ) (A B C D E : ℚ) :=
  C + attempts (2/16) k*A + chance (2/16) k*attempts (6/16) m*B +
    rate k m*D + (1-rate k m)*E

theorem finiteBill (k m : ℕ) (A B C D E : ℚ)
    (h : chance (2/16) k≠0) (g : chance (6/16) m≠0) :
    mean k m A B C D E/rate k m =
      8*A/chance (6/16) m+8*B/3+D+(C+(1-rate k m)*E)/rate k m := by
  unfold mean rate
  have u : attempts (2/16) k=8*chance (2/16) k := by rw [paid];ring
  have v : attempts (6/16) m=8/3*chance (6/16) m := by rw [paid];ring
  rw [u,v]
  field_simp
  ring

theorem sampleCaps : 99/100 < rate 48 12 ∧ rate 48 12<1 ∧ rate 1 1=12/256 := by
  unfold rate
  simp only [finiteChance]
  norm_num

end BitRace.OrbitEnd.Joint

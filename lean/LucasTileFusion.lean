import LucasTileVisits
import LucasTileClock

/-! 对按访问量计费的候选方案，显式列出工作量与访问量的关系假设。
若算法改写了乘法或约化使假设失效，不能套用此必要条件。 -/
namespace BitRace.EF.Criterion.LucasTileFusion
open Sweep LucasSweep LucasLocal Finset
variable {Q : Type} {K H J N L b G T : ℕ}

/-- 一次访问一个窗口按 H 次窄列访问折算。若每 G 份原数位工作
至少需要一次窄列访问，且装入 b 位数，则控制带和其它费用即使免费也有此界。 -/
theorem volume [NeZero H] (p : Policy Q (LucasTiles.width K H)) (qs : List Q)
    (cs : Rows (LucasTiles.width K H)) (hn : cs.length ≤ N) (fit : b ≤ K*(H*N))
    (work : L*(H*N)^2 ≤ G*(H*∑ i ∈ Ico J N, LucasVisits.count p i qs cs))
    (pay : (LucasLocal.run p J qs cs).1 ≤ T) :
    12*L*b^2 ≤ G*K*T := by
  rw [LucasVisits.exactCost p qs cs hn,LucasTiles.width_eq] at pay
  let c := ∑ i ∈ Ico J N, LucasVisits.count p i qs cs
  have h : 12*K*(H*c) ≤ T := by
    apply le_trans _ pay
    unfold bits
    change _ ≤ 4*((3*K+1+1)*H)*c
    linarith only [Nat.zero_le (H*c)]
  calc
    _ ≤ 12*L*(K*(H*N))^2 := by gcongr
    _ = (12*K*K)*(L*(H*N)^2) := by ring
    _ ≤ (12*K*K)*(G*(H*c)) := Nat.mul_le_mul_left _ work
    _ = G*K*(12*K*(H*c)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem threshold (lower : 12*131072*131072^2 ≤ G*16384*T)
    (cap : T ≤ 16*131072^2/25) : 150 ≤ G := by
  have := LucasTileClock.necessary (by decide : 0 < 131072) lower cap
  omega

/-- 把 f 次平方合起来，且每组仍需至少 N 趟完整扫描（含最后不满组）。
此时每趟至多折合 f*H 轮，给出整段的必要条件。 -/
theorem batches {f r : ℕ} [NeZero H] (fit : b ≤ K*(H*N)) (hb : 0 < b)
    (cover : L ≤ f*r) (pay : r*N*cost (LucasTiles.width K H) N ≤ T)
    (cap : T ≤ 16*b^2/25) : 75*L ≤ 4*(f*H)*K := by
  rw [LucasTileClock.physical] at pay
  apply LucasTileClock.necessary hb _ cap
  apply LucasTileClock.multiply fit _ pay
  exact (Nat.mul_le_mul_right _ cover).trans (le_of_eq (by ring))

theorem fourOrEight {f r : ℕ} (hf : f=4 ∨ f=8) (cover : 131072 ≤ f*r)
    (pay : r*3*cost (LucasTiles.width 16384 3) 3 ≤ T) : 16*131072^2/25 < T := by
  by_contra! cap
  have := batches (by decide : 131072 ≤ 16384*(3*3)) (by decide) cover pay cap
  omega

end BitRace.EF.Criterion.LucasTileFusion

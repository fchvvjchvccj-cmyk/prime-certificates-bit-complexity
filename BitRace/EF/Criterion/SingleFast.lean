import BitRace.EF.Criterion.SmoothRatio
import BitRace.EF.Criterion.SingleProof
import BitRace.EF.Criterion.Witness
import BitRace.Speed

/-! 大位数不需要显式检查完全幂。仍须精确核验所选模数、实际行和系数和。 -/

namespace BitRace.EF.Criterion.Single

open UniformPair UniformPair.Single Smooth Hexagon

variable {n r b C t : ℕ}

theorem large_shifts (hr : limit b < r) : cutoff b ≤ shifts b r := by
  let z := (3*r).sqrt
  have h₁ : (b+10)^2 < 12*r := by unfold limit at hr; omega
  have h₂ : 3*r < (z+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have h₃ : (b+10)^2 < (2*(z+1))^2 := by nlinarith only [h₁,h₂]
  have h₄ := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp h₃
  have h₅ : b^2 ≤ 2*((b+1)*(z+1)) := by nlinarith
  change b^2/12 ≤ (b+1)*(z+1)/6+1+r.size
  omega

theorem detected (hn : 2 ≤ n) (hb : 8 ≤ n.size) (hr : 0 < r) (hrn : r < n)
    (h : Long n r (limit n.size)) (cop : r.Coprime n)
    (win : scan n r (shifts n.size r) = true) : Witnesses n (cutoff n.size) := by
  have hr' : limit n.size < r := long_size hr h cop
  have small := (room hb hr').2
  have ok := (scan_iff hn hr (small.trans hrn)).mp win
  intro q hq
  obtain ⟨hp,hf⟩ := mem_pool.mp hq
  have lo := hp.two_le
  have hi := hf.trans (large_shifts hr')
  have hh := (ok (q-1) (by omega) (by omega)).1
  rw [← Nat.cast_one,← Nat.cast_add,show 1+(q-1) = q by omega] at hh
  exact power_one_iff.mp (by simpa only [Nat.cast_one] using hh)

theorem scan_only (hn : 2 ≤ n) (hb : 2^20 ≤ n.size) (hr : 0 < r) (hrn : r < n)
    (h : Long n r (limit n.size)) (cop : r.Coprime n) :
    scan n r (shifts n.size r) = true ↔ n.Prime := by
  have hl : 8 ≤ n.size := by omega
  refine ⟨fun win => via_second hn hl hr hrn h cop (fun hc => ?_) win,
    fun hp => ((reduced_iff hn hl hr hrn h cop).mpr hp).2⟩
  exact other hn hb hc (detected hn hl hr hrn h cop win)

/-- 只对每个平移单列付费的初始版本成立。常数 C 可以不同，但不能随位数增长。 -/
theorem separate_rows (hb : 65 ≤ b) (hc : C+2 ≤ b) (hr : b^2 < r)
    (ht : b*r.sqrt-1 ≤ t) : CM.V b+C < t := by
  have hs : b ≤ r.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact hr.le)
  have h₁ := (CM.V_lt_U hb).trans (CM.U_lt_mul_pred hb)
  rw [Nat.mul_sub,mul_one] at h₁
  have := Nat.mul_le_mul_left b hs
  omega

/-- 降阶后，一次全宽行写入或每行一次 b 步操作仍然超时。
    必须由具体实现证明这些指令位置确实存在且没有重叠。 -/
theorem one_row (hb : 65 ≤ b) (hc : C ≤ b) (hr : limit b < r)
    (ht : b * min r (shifts b r) ≤ t) : CM.U b+C < t := by
  have big : b ≤ cutoff b := by
    have hh : 12*b ≤ b^2 := by nlinarith
    unfold cutoff
    omega
  have le : cutoff b ≤ limit b := by
    unfold cutoff limit
    have h : b^2 ≤ (b+10)^2 := by nlinarith
    omega
  have ll := Nat.mul_le_mul_left b (big.trans (le_min (le.trans hr.le) (large_shifts hr)))
  have h₁ := CM.U_lt_mul_pred hb
  rw [Nat.mul_sub,mul_one] at h₁
  omega

end BitRace.EF.Criterion.Single

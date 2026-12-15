import LucasDigit

/-! 有限傅里叶展开后的清单界。旧寄存器之间不要求独立。 -/
namespace LucasPacket
open Finset

/-- 将新频率零项分离后的误差估计，振幅已含全部归一化。 -/
theorem oscillation {I : Type*} (s : Finset I) (c w : I → ℂ) (L E : ℝ)
    (size : ∑ i ∈ s, ‖c i‖ ≤ L) (h : ∀ i ∈ s, ‖w i‖ ≤ E) (he : 0 ≤ E) :
    ‖∑ i ∈ s, c i*w i‖ ≤ L*E := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right size he)
  rw [Finset.sum_mul]
  exact sum_le_sum fun i hi => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _)

/-- 旧观察质量之和至多一。每个旧观察使用自己的清单。 -/
theorem decoder {I J : Type*} (rows : Finset I) (out : I → Finset J)
    (mass : I → ℝ) (box : I → J → ℝ) (M A E : ℝ)
    (hm : ∀ i ∈ rows, 0 ≤ mass i) (ha : 0 ≤ A) (he : 0 ≤ E)
    (limit : ∀ i ∈ rows, ((out i).card : ℝ) ≤ M) (hn : 0 ≤ M)
    (total : ∑ i ∈ rows, mass i ≤ 1)
    (err : ∀ i ∈ rows, ∀ j ∈ out i, box i j ≤ mass i*A + E) :
    ∑ i ∈ rows, ∑ j ∈ out i, box i j ≤ M*(A + rows.card*E) := by
  calc
    _ ≤ ∑ i ∈ rows, M*(mass i*A+E) := by
      refine sum_le_sum fun i hi => ?_
      have a := sum_le_card_nsmul (out i) (box i) _ (err i hi)
      rw [nsmul_eq_mul] at a
      exact a.trans (mul_le_mul_of_nonneg_right (limit i hi)
        (add_nonneg (mul_nonneg (hm i hi) ha) he))
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (by simpa using mul_le_mul_of_nonneg_right total ha) _) hn

/-- 任意缓存和穿越消息只要可枚举，就只需对输出联合胞腔取并集。 -/
theorem packet {I J Z : Type*} [DecidableEq Z] (codes : Finset I)
    (predict : I → J) (cell : J → Finset Z) (cheap : Finset Z) (B : ℕ)
    (replay : ∀ z ∈ cheap, ∃ i ∈ codes, z ∈ cell (predict i))
    (bound : ∀ j, (cell j).card ≤ B) :
    cheap.card ≤ codes.card * B := by
  have sub : cheap ⊆ codes.biUnion (fun i => cell (predict i)) := by
    intro z hz
    exact mem_biUnion.mpr (replay z hz)
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul codes (fun i => (cell (predict i)).card) B
    (fun i _ => bound _)

/-- 已交付的高度可能下降，仅统计严格刷新最高纪录的区间。 -/
theorem records (f : ℕ) (a : List Bool) (H Y : ℕ)
    (run : Y ≤ H * (2^f)^a.count true) (target : ℕ) (reach : H*2^target ≤ Y)
    (pos : 0 < H) : target ≤ f*a.count true := by
  rw [← pow_mul] at run
  have h := Nat.le_of_mul_le_mul_left (reach.trans run) pos
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- 把每组的穿越收费转成整体的三次量级乘积不等式。 -/
theorem cubic (b packets f C D scans time : ℕ)
    (many : b ≤ C*f*packets) (pay : b*packets ≤ D*scans)
    (unit : b*scans ≤ time) : b^3 ≤ C*D*f*time := by
  calc
    _ ≤ b*b*(C*f*packets) := by rw [pow_succ,pow_two]; gcongr
    _ = C*f*b*(b*packets) := by ring
    _ ≤ C*f*b*(D*scans) := by gcongr
    _ = C*D*f*(b*scans) := by ring
    _ ≤ _ := by gcongr

end LucasPacket

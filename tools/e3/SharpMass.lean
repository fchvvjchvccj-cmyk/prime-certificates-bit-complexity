import tools.e3.SharpChunk

/-! 大段使用更小的误差因子，不需要导入外部解析数论库。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}

theorem thin (h : Band S (2^l)) : l*S.card ≤ 4*2^l := by
  let Q := 2^l
  have sub : S ⊆ (range (Q+1)).filter Nat.Prime := fun q m =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt (h q m).2.1),(h q m).1⟩
  have small : ∏ q ∈ S, q ≤ 4^Q :=
    (Nat.le_of_dvd (primorial_pos Q) (prod_dvd_prod_of_subset _ _ _ sub)).trans
      (primorial_le_four_pow Q)
  suffices (2:ℕ)^(l*S.card) ≤ 2^(4*Q) from
    le_of_not_gt (fun bad => this.not_gt (Nat.pow_lt_pow_right (by decide) bad))
  calc
    _ = ∏ _q ∈ S, Q := by rw [prod_const,pow_mul]
    _ ≤ ∏ q ∈ S, q^2 := prod_le_prod (fun q m => (h q m).2.2)
    _ ≤ _ := by
      rw [prod_pow]
      apply (Nat.pow_le_pow_left small 2).trans
      rw [← pow_mul,show (4:ℕ) = 2^2 by decide,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by norm_num;omega)

theorem sharp_sum (h : Band S (2^l)) (big : 64 ≤ l) :
    l*((∑ q ∈ S, 2^l/q)+S.card) ≤ (l+7)*2^l := by
  let z := l/2-1
  have lo (q : ℕ) (a : q ∈ S) : 2^z < q := by
    by_contra! ge
    have k := (h q a).2.2.trans (Nat.pow_le_pow_left ge 2)
    rw [← pow_mul] at k
    exact k.not_gt (Nat.pow_lt_pow_right (by decide) (by unfold z;omega))
  have eq : 2^l = 2^z*2^(l-z) := by rw [← pow_add,Nat.add_sub_of_le (by unfold z;omega)]
  have b := removed h eq lo
  rw [← pow_mul,← pow_mul] at b
  have up : l*(∑ q ∈ S, 2^l/q) ≤ (l-z)*(2*2^l) :=
    le_of_not_gt (fun bad => b.not_gt (Nat.pow_lt_pow_right (by decide) bad))
  have top := Nat.mul_le_mul_right (2^l) (by unfold z;omega : (l-z)*2 ≤ l+3)
  rw [mul_add]
  exact (Nat.add_le_add up (thin h)).trans (by rw [← mul_assoc];nlinarith only [top])

theorem sharp_mass (h : Band S (2^l)) (big : 64 ≤ l) :
    ∑ q ∈ S, 1/(q:ℝ) ≤ 9/8 := by
  have hn : (0:ℝ) < (↑((2:ℕ)^l):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ S, (↑(2^l/q) + (1:ℝ)) := by
      apply sum_le_sum
      intro q hq
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by exact_mod_cast (h q hq).1.pos),mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ (2^l) (h q hq).1.pos).le
    _ ≤ _ := by
      rw [sum_add_distrib,← Nat.cast_sum,sum_const,nsmul_eq_mul,mul_one,
        ← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<8)]
      suffices ((∑ q ∈ S, 2^l/q)+S.card)*8 ≤ 2^l*9 by exact_mod_cast this
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < l)
      have := Nat.mul_le_mul_right (2^l) (by omega : (l+7)*8 ≤ l*9)
      nlinarith only [this,sharp_sum h big]

theorem sharp_loss (h : Band S (2^l)) (big : 64 ≤ l) : loss S ≤ 2^5*density S := by
  rw [← div_le_iff₀ (density_pos (fun _ a => (h _ a).1))]
  apply (loss_exp h).trans
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2^5),Real.exp_le_exp,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [sharp_mass h big,Real.log_two_gt_d9]

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval

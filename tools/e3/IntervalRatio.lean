import tools.e3.IntervalMass

/-! 理想密度和分段递推的误差因子。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}

def density (S : Finset ℕ) : ℝ := ∏ q ∈ S, (1-1/(q:ℝ))
def loss (S : Finset ℕ) : ℝ := ∏ q ∈ S, (1+2/(q:ℝ))

theorem factor_pos (hq : Nat.Prime q) : (0:ℝ) < 1-1/(q:ℝ) := by
  have h : 1 < (q:ℝ) := by exact_mod_cast hq.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)

theorem density_pos (h : ∀ q ∈ S, Nat.Prime q) : 0 < density S :=
  prod_pos fun q hq => factor_pos (h q hq)

theorem density_le (h : ∀ q ∈ S, Nat.Prime q) : density S ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [density]
  | @insert a S ha ih =>
    have h' : ∀ q ∈ S, Nat.Prime q := fun q m => h q (mem_insert_of_mem m)
    rw [density,prod_insert ha]
    exact (mul_le_of_le_one_left (density_pos h').le
      (sub_le_self _ (by positivity))).trans (ih h')

theorem loss_ge : 1 ≤ loss S := by
  induction S using Finset.induction_on with
  | empty => simp [loss]
  | @insert a S ha ih =>
    rw [loss,prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) ih

theorem fraction {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1/2) :
    (1+2*x)/(1-x) ≤ Real.exp (3*x) := by
  have e := Real.sum_le_exp_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) lo) 4
  norm_num [sum_range_succ,Nat.factorial] at e
  apply le_trans _ e
  rw [div_le_iff₀ (by linarith : (0:ℝ) < 1-x)]
  have sq : x^2 ≤ 1/4 := by nlinarith
  have h := mul_nonneg (sq_nonneg x) (show 0 ≤ 1-3*x^2 by linarith)
  linarith only [h]

theorem ratio (hq : Nat.Prime q) :
    (1+2/(q:ℝ))/(1-1/(q:ℝ)) ≤ Real.exp (3*(1/(q:ℝ))) := by
  have hp : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [← mul_one_div (2:ℝ)]
  exact fraction (by positivity) (one_div_le_one_div_of_le (by norm_num) hp)

theorem loss_exp (h : Band S Q) :
    loss S / density S ≤ Real.exp (3*∑ q ∈ S, 1/(q:ℝ)) := by
  rw [loss,density,← prod_div_distrib]
  calc
    _ ≤ ∏ q ∈ S, Real.exp (3*(1/(q:ℝ))) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [prod_insert ha,prod_insert ha]
        exact mul_le_mul (ratio (h a (mem_insert_self _ _)).1)
          (ih (fun q m => h q (mem_insert_of_mem m)))
          (prod_nonneg fun q m => div_nonneg (by positivity)
            (factor_pos (h q (mem_insert_of_mem m)).1).le) (by positivity)
    _ ≤ _ := by rw [← Real.exp_sum,← mul_sum]

theorem loss_bound (h : Band S Q) (pos : 1 < Q) : loss S ≤ 2^11*density S := by
  rw [← div_le_iff₀ (density_pos (fun _ a => (h _ a).1))]
  apply (loss_exp h).trans
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2^11),
    Real.exp_le_exp,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [mass h pos,Real.log_two_gt_d9]

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval

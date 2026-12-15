import BitRace.Replay.LocalTiny

/-! Rounding the coefficients of a rational combination of two
integer polynomials. Bound the residual by the two coefficient sums. -/
namespace BitRace.LocalNorm.Short
open Finset Polynomial
variable {P Q : ℚ[X]} {f g w : ℤ[X]} {d k H : ℕ}

noncomputable def down (P : ℚ[X]) : ℤ[X] :=
  ∑ i ∈ range (P.natDegree+1), C ⌊P.coeff i⌋ * X^i

theorem drop_coeff (P : ℚ[X]) (i : ℕ) : (down P).coeff i = ⌊P.coeff i⌋ := by
  rw [down,finsetSum_coeff,sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ ne
    rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm ne)]
  · intro h
    rw [mem_range] at h
    rw [coeff_C_mul_X_pow,ite_eq_left rfl,coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem drop_deg (P : ℚ[X]) : (down P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [drop_coeff,coeff_eq_zero_of_natDegree_lt hi]
  simp

noncomputable def frac (P : ℚ[X]) := P - reduce ℚ (down P)

theorem frac_small (P : ℚ[X]) (i : ℕ) : |(frac P).coeff i| ≤ 1 := by
  rw [frac,coeff_sub,reduce,coeff_map,drop_coeff,Int.coe_castRingHom]
  have lo := Int.floor_le (P.coeff i)
  have hi := Int.lt_floor_add_one (P.coeff i)
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith

noncomputable def mass (f : ℤ[X]) := ∑ i ∈ range (f.natDegree+1), (f.coeff i).natAbs

theorem mass_le (deg : f.natDegree < k) (hi : Height f H) : mass f ≤ k*H := by
  have h := sum_le_card_nsmul (range (f.natDegree+1)) (fun i => (f.coeff i).natAbs)
    H (fun i _ => hi i)
  rw [card_range,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ deg)

theorem product_bound (f : ℤ[X]) (P : ℚ[X]) (i : ℕ) :
    |(frac P * reduce ℚ f).coeff i| ≤ (mass f : ℚ) := by
  have eq : reduce ℚ f =
      ∑ j ∈ range (f.natDegree+1), C ((f.coeff j:ℤ):ℚ)*X^j := by
    conv_lhs => rw [reduce,f.as_sum_range_C_mul_X_pow]
    simp only [Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
      Int.coe_castRingHom]
  rw [eq,Finset.mul_sum,finsetSum_coeff,mass,Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [← mul_assoc,mul_comm (frac P),mul_assoc,coeff_C_mul,coeff_mul_X_pow',abs_mul]
  have val : ((f.coeff j).natAbs:ℚ) = |((f.coeff j:ℤ):ℚ)| := by
    rw [Nat.cast_natAbs,Int.cast_abs]
  rw [val]
  split
  · exact mul_le_of_le_one_right (abs_nonneg _) (frac_small _ _)
  · simp

noncomputable def rest (w f g : ℤ[X]) (P Q : ℚ[X]) :=
  w - (down P * f + down Q * g)

theorem small_rest (eq : P*reduce ℚ f+Q*reduce ℚ g = reduce ℚ w) :
    Height (rest w f g P Q) (mass f+mass g) := by
  have h : reduce ℚ (rest w f g P Q) = frac P*reduce ℚ f + frac Q*reduce ℚ g := by
    simp only [rest,frac,reduce,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul] at *
    linear_combination -eq
  intro i
  have le : |(reduce ℚ (rest w f g P Q)).coeff i| ≤ ((mass f + mass g:ℕ):ℚ) := by
    rw [h,coeff_add,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (product_bound _ _ _) (product_bound _ _ _))
  rw [reduce,coeff_map,Int.coe_castRingHom] at le
  change |(((rest w f g P Q).coeff i : ℤ) : ℚ)| ≤ _ at le
  rw [← Int.cast_abs,← Nat.cast_natAbs] at le
  exact_mod_cast le

end BitRace.LocalNorm.Short

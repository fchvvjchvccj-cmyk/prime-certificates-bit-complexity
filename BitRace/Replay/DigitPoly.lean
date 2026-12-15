import BitRace.Replay.DigitLift

/-! With a vanishing carry only a quadratic remains. Otherwise
the short multiplier leaves two explicit cubic possibilities. -/
namespace BitRace.DigitClass
open Polynomial
variable {F D E x y k B s : ℕ} {t w : ℤ}

noncomputable def quad (D E : ℕ) : ℤ[X] :=
  C 1 * X^2 + C (-(D:ℤ)) * X^1 + C (E:ℤ) * X^0

noncomputable def cube (F D E s : ℕ) (t w : ℤ) : ℤ[X] :=
  let z := (shift F E s:ℤ) - w
  C ((F:ℤ)*s) * X^3 + C (-(F:ℤ)*t) * X^2 +
    C ((F:ℤ)*z-t+s*D) * X^1 + C (z-s*E) * X^0

theorem quad_deg (D E : ℕ) : quad D E ≠ 0 ∧ (quad D E).natDegree ≤ 2 := by
  constructor
  · intro e
    have h := congrArg (fun P : ℤ[X] => P.coeff 2) e
    simp only [quad,coeff_add,coeff_C_mul_X_pow,coeff_zero] at h
    norm_num at h
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [quad,coeff_add,coeff_C_mul_X_pow]
    split_ifs <;> omega

theorem cube_deg (fp : 0 < F) (sp : 0 < s) (D E : ℕ) (t w : ℤ) :
    cube F D E s t w ≠ 0 ∧ (cube F D E s t w).natDegree ≤ 3 := by
  constructor
  · intro e
    have h := congrArg (fun P : ℤ[X] => P.coeff 3) e
    simp only [cube,coeff_add,coeff_C_mul_X_pow,coeff_zero] at h
    norm_num [fp.ne',sp.ne'] at h
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [cube,coeff_add,coeff_C_mul_X_pow]
    split_ifs <;> omega

theorem flat (rep : Digits F D E x y 0) : (quad D E).IsRoot (x:ℤ) := by
  have e : (x:ℤ)+y = D := by
    have h := rep.sum
    rw [mul_zero,add_zero] at h
    exact_mod_cast h
  have m : (x:ℤ)*y = E := by simpa using congrArg (Nat.cast : ℕ → ℤ) rep.product
  simp only [IsRoot,quad,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  linear_combination (x:ℤ)*e - m

theorem cut (rep : Digits F D E x y k) (eq : lift F E s t x k = w) :
    (cube F D E s t w).IsRoot (x:ℤ) := by
  have e : (x:ℤ)+y = D+(F:ℤ)*k := by exact_mod_cast rep.sum
  have z : (x:ℤ)*y+k = E := by exact_mod_cast rep.product
  have rel : (k:ℤ)*(F*x+1) + D*x = E+(x:ℤ)^2 := by
    linear_combination z - (x:ℤ)*e
  unfold lift at eq
  simp only [IsRoot,cube,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  linear_combination ((F:ℤ)*x+1)*eq + (s:ℤ)*rel

theorem cases_three (rep : Digits F D E x y k) (room : Room F E B)
    (h : Near F D (2*B) s t) :
    (x ≤ D ∧ (quad D E).IsRoot (x:ℤ)) ∨
    (x < B ∧ ((cube F D E s t 0).IsRoot (x:ℤ) ∨
      (cube F D E s t F).IsRoot (x:ℤ))) := by
  rcases Nat.eq_zero_or_pos k with e|pos
  · subst k
    have := rep.sum
    rw [mul_zero,add_zero] at this
    exact Or.inl ⟨by omega,flat rep⟩
  refine Or.inr ⟨(rep.tight room pos).1,?_⟩
  exact (branch rep room h pos).imp (cut rep) (cut rep)

end BitRace.DigitClass

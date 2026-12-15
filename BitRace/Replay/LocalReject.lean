import BitRace.Replay.LocalIsolate

/-! An inexpensive necessary size test for candidates below the
cyclotomic degree. Absolute values are taken before reduction. -/
namespace BitRace.LocalNorm.Short
open Polynomial Finset
variable {n h : ℕ} {f : ℤ[X]}

theorem on_circle (f : ℤ[X]) {z : ℂ} (unit : ‖z‖ = 1) :
    ‖(reduce ℂ f).eval z‖ ≤ (mass f:ℝ) := by
  have eq : reduce ℂ f =
      ∑ j ∈ range (f.natDegree+1), C ((f.coeff j:ℤ):ℂ)*X^j := by
    conv_lhs => rw [reduce,f.as_sum_range_C_mul_X_pow]
    simp only [Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
      Int.coe_castRingHom]
  rw [eq,eval_finsetSum,mass,Nat.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,norm_mul,norm_pow,unit,one_pow,mul_one,
    Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]

theorem at_origin (f : ℤ[X]) {z : ℂ} (root : IsPrimitiveRoot z h) :
    (((equation h f).coeff 0:ℤ):ℂ) =
      ∏ y ∈ primitiveRoots h ℂ, -(reduce ℂ f).eval y := by
  change (Int.castRingHom ℂ) ((equation h f).coeff 0) = _
  rw [← coeff_map]
  change (reduce ℂ (equation h f)).coeff 0 = _
  rw [spread f root,coeff_zero_eq_eval_zero,eval_prod]
  simp

theorem upper (pos : 0 < h) (f : ℤ[X]) :
    ((equation h f).coeff 0).natAbs ≤ (mass f)^h.totient := by
  let : NeZero (h:ℂ) := ⟨by exact_mod_cast pos.ne'⟩
  obtain ⟨z,root⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ h
  have le : ‖(((equation h f).coeff 0:ℤ):ℂ)‖ ≤ ((mass f:ℝ)^h.totient) := by
    rw [at_origin f root,norm_prod,← root.card_primitiveRoots,← prod_const]
    apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro y hy
    rw [norm_neg]
    exact on_circle _ (((mem_primitiveRoots pos).mp hy).norm'_eq_one pos.ne')
  rw [Complex.norm_intCast,← Int.cast_abs,← Nat.cast_natAbs] at le
  exact_mod_cast le

theorem nonzero (pos : 0 < h) (nz : f ≠ 0) (deg : f.natDegree < h.totient) :
    (equation h f).coeff 0 ≠ 0 := by
  let : NeZero (h:ℂ) := ⟨by exact_mod_cast pos.ne'⟩
  obtain ⟨z,root⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ h
  intro bad
  have e := at_origin f root
  rw [bad,Int.cast_zero] at e
  obtain ⟨y,hy,zero⟩ := prod_eq_zero_iff.mp e.symm
  have w : (reduce ℂ f).eval y = 0 := neg_eq_zero.mp zero
  have cyc : (reduce ℂ (cyclotomic h ℤ)).eval y = 0 := by
    rw [reduce,map_cyclotomic]
    exact isRoot_cyclotomic_iff.mpr ((mem_primitiveRoots pos).mp hy)
  obtain ⟨A,B,rel⟩ := coprime pos nz deg
  let u := algebraMap ℚ ℂ
  have eq : u.comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := Subsingleton.elim _ _
  have map := congrArg (fun P : ℚ[X] => (P.map u).eval y) rel
  unfold reduce at w cyc rel
  simp only [reduce,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,eq,
    eval_add,eval_mul,w,cyc,mul_zero,add_zero,Polynomial.map_one,eval_one] at map
  exact zero_ne_one map

theorem needed (ok : Pass n h f) (nz : f ≠ 0) (deg : f.natDegree < h.totient) :
    n ≤ (mass f)^h.totient :=
  (Nat.le_of_dvd (Int.natAbs_pos.mpr (nonzero ok.1 nz deg))
    (Int.natCast_dvd.mp ok.2.2.1)).trans (upper ok.1 f)

end BitRace.LocalNorm.Short

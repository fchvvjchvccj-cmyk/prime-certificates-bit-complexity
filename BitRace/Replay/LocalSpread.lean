import BitRace.LiftingRace

/-! Local congruence via the first two coefficients of a cyclotomic
resultant. The polynomial relation is supplied over the integers. -/
namespace BitRace.LocalNorm
open Polynomial Finset
variable {h n p : ℕ} {K : Type} [Field K]

noncomputable def line (f : ℤ[X]) : ℤ[X][X] :=
  C X - f.map (C : ℤ →+* ℤ[X])

noncomputable def equation (h : ℕ) (f : ℤ[X]) : ℤ[X] :=
  (cyclotomic h ℤ[X]).resultant (line f) h.totient f.natDegree

def Pass (n h : ℕ) (f : ℤ[X]) : Prop :=
  0 < h ∧ h.Coprime n ∧ (n:ℤ) ∣ (equation h f).coeff 0 ∧
    n.Coprime ((equation h f).coeff 1).natAbs

noncomputable def reduce (K : Type) [Field K] (f : ℤ[X]) :=
  f.map (Int.castRingHom K)

theorem line_map (K : Type) [Field K] (f : ℤ[X]) :
    (line f).map (mapRingHom (Int.castRingHom K)) =
      C X - (reduce K f).map (C : K →+* K[X]) := by
  have eq : (mapRingHom (Int.castRingHom K)).comp C =
      (C : K →+* K[X]).comp (Int.castRingHom K) := Subsingleton.elim _ _
  rw [line,reduce,Polynomial.map_sub,map_C,Polynomial.map_map,Polynomial.map_map,eq]
  simp

theorem eval_line (f : ℤ[X]) (z : K) :
    ((line f).map (mapRingHom (Int.castRingHom K))).eval (C z) =
      X - C ((reduce K f).eval z) := by
  rw [line_map,eval_sub,eval_C,eval_map,eval₂_at_apply]

theorem spread (f : ℤ[X]) {z : K} (hz : IsPrimitiveRoot z h) :
    reduce K (equation h f) =
      ∏ x ∈ primitiveRoots h K, (X - C ((reduce K f).eval x)) := by
  let φ := mapRingHom (Int.castRingHom K)
  change φ ((cyclotomic h ℤ[X]).resultant (line f) h.totient f.natDegree) = _
  rw [← resultant_map_map,map_cyclotomic,← natDegree_cyclotomic h K[X]]
  have cyc : cyclotomic h K[X] =
      ∏ x ∈ primitiveRoots h K, ((X : K[X][X])-C (C x)) := by
    rw [← map_cyclotomic h (C : K →+* K[X]),cyclotomic_eq_prod_X_sub_primitiveRoots hz,
      Polynomial.map_prod]
    simp
  have bound : ((line f).map φ).natDegree ≤ f.natDegree := by
    refine natDegree_map_le.trans ((natDegree_sub_le _ _).trans ?_)
    exact max_le (by simp) natDegree_map_le
  rw [cyc,resultant_prod_left _ _ _ _ (by simp) bound]
  apply prod_congr rfl
  intro x _
  rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ bound]
  exact eval_line f x

end BitRace.LocalNorm

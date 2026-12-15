import BitRace.ResolventRace

/-! A trace calculation directly in the residue field. This
also applies in positive characteristic, with no division by h. -/
namespace BitRace.PowerClass.Scalar.Transfer
open Polynomial Finset
open scoped Classical
variable {n h t : ℕ}

theorem mapped_traces {K : Type} [Field K] {z : K} (hz : IsPrimitiveRoot z h) (j : ℕ) :
    ((cycloTrace h j:ℤ):K) = ∑ z ∈ primitiveRoots h K, z^j := by
  let S := primitiveRoots h K
  let r := (cyclotomic h ℤ).reverse
  have back (i : ℕ) : (front S id).coeff i = (r.coeff i:K) := by
    rw [← backwards]
    have eq : (∏ a ∈ S, (X-C (id a))) = LocalNorm.reduce K (cyclotomic h ℤ) := by
      rw [LocalNorm.reduce,map_cyclotomic,cyclotomic_eq_prod_X_sub_primitiveRoots hz]
      rfl
    rw [eq,coeff_reverse,LocalNorm.reduce,(cyclotomic.monic h ℤ).natDegree_map,coeff_map]
    unfold r
    rw [coeff_reverse]
    rfl
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [cycloTrace]
      simp [hz.card_primitiveRoots]
    | succ k =>
      have eq := newton S id k
      simp only [back,id_eq] at eq
      have one : (r.coeff 0:K) = 1 := by
        rw [← back,front,coeff_zero_eq_eval_zero,eval_prod]
        simp
      rw [sum_range_succ,Nat.sub_self,one,one_mul] at eq
      rw [cycloTrace]
      change (((-(r.coeff (k+1)*((k:ℤ)+1))-
        ∑ i : Fin k, r.coeff (k-i.val)*cycloTrace h (i.val+1)):ℤ):K) = _
      push_cast
      have sum : (∑ i : Fin k, (r.coeff (k-i.val):K) * (cycloTrace h (i.val+1):K)) =
          ∑ i ∈ range k, (r.coeff (k-i):K) * (∑ x ∈ S, x^(i+1)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => (r.coeff (k-i):K) *
          (∑ x ∈ S, x^(i+1))) k]
        apply sum_congr rfl
        intro i _
        rw [ih (i.val+1) (by omega)]
      rw [sum]
      change _ = ∑ z ∈ S, z^(k+1)
      linear_combination -eq


noncomputable def sumAt (h : ℕ) (f : ℤ[X]) : ℤ :=
  let u := f%ₘ(X^h-C 1)
  ∑ j ∈ range h, u.coeff j * cycloTrace h j

theorem trace_eval {K : Type} [Field K] {z : K} (hz : IsPrimitiveRoot z h) (pos : 0 < h)
    (f : ℤ[X]) :
    (sumAt h f:K) = ∑ y ∈ primitiveRoots h K, (LocalNorm.reduce K f).eval y := by
  let u := f%ₘ(X^h-C 1)
  have ne : (X^(h:ℕ)-C (1:ℤ)) ≠ 1 := by
    intro e
    have d := congrArg natDegree e
    rw [natDegree_X_pow_sub_C,natDegree_one] at d
    omega
  have deg : u.natDegree < h :=
    (natDegree_modByMonic_lt _ (monic_X_pow_sub_C _ pos.ne') ne).trans_eq
      (natDegree_X_pow_sub_C _)
  change ((∑ j ∈ range h, u.coeff j * cycloTrace h j:ℤ):K) = _
  rw [Int.cast_sum]
  simp_rw [Int.cast_mul,mapped_traces hz,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  have root := (mem_primitiveRoots pos).mp hy
  have e : (LocalNorm.reduce K u).eval y = (LocalNorm.reduce K f).eval y := by
    unfold u
    rw [modByMonic_eq_sub_mul_div]
    simp [LocalNorm.reduce,root.pow_eq_one]
  rw [← e,LocalNorm.reduce,eval_eq_sum_range' (n := h)
    (natDegree_map_le.trans_lt deg)]
  simp only [coeff_map,Int.coe_castRingHom]

end BitRace.PowerClass.Scalar.Transfer

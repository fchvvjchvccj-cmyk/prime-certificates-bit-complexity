import BitRace.Replay.QuotientSimple
import BitRace.Replay.QuotientNewton

/-! Traces of small powers can be tabulated using only the
integer coefficients of the cyclotomic polynomial. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
open scoped Classical

theorem back_coeff (L : ℤ[X]) (i : ℕ) :
    (LocalNorm.reduce Closure L).reverse.coeff i = (L.reverse.coeff i : Closure) := by
  rw [coeff_reverse,coeff_reverse,LocalNorm.reduce,natDegree_map_eq_of_injective
    (show Function.Injective (Int.castRingHom Closure) from Int.cast_injective),coeff_map]
  rfl

noncomputable def cycloTrace (h : ℕ) : ℕ → ℤ
  | 0 => h.totient
  | k+1 =>
    let f := (cyclotomic h ℤ).reverse
    (-(f.coeff (k+1)*((k:ℤ)+1)) -
      ∑ i : Fin k, f.coeff (k-i.val) * cycloTrace h (i.val+1))
termination_by k => k
decreasing_by omega

variable {n h t : ℕ}

theorem traces (pos : 0 < h) (j : ℕ) :
    ((cycloTrace h j:ℤ):Closure) = ∑ z ∈ primitiveRoots h Closure, z^j := by
  let : NeZero (h:Closure) := ⟨by exact_mod_cast pos.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Closure h
  let S := primitiveRoots h Closure
  let r := (cyclotomic h ℤ).reverse
  have back (i : ℕ) : (front S id).coeff i = (r.coeff i:Closure) := by
    rw [← backwards]
    have eq : (∏ a ∈ S, (X-C (id a))) = LocalNorm.reduce Closure (cyclotomic h ℤ) := by
      rw [LocalNorm.reduce,map_cyclotomic,cyclotomic_eq_prod_X_sub_primitiveRoots hz]
      rfl
    rw [eq,back_coeff]
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [cycloTrace]
      simp [hz.card_primitiveRoots]
    | succ k =>
      have eq := newton S id k
      simp only [back,id_eq] at eq
      have one : (r.coeff 0:Closure) = 1 := by
        rw [← back,front,coeff_zero_eq_eval_zero,eval_prod]
        simp
      rw [sum_range_succ,Nat.sub_self,one,one_mul] at eq
      rw [cycloTrace]
      change (((-(r.coeff (k+1)*((k:ℤ)+1))-
        ∑ i : Fin k, r.coeff (k-i.val)*cycloTrace h (i.val+1)):ℤ):Closure) = _
      push_cast
      have sum : (∑ i : Fin k, (r.coeff (k-i.val):Closure) * (cycloTrace h (i.val+1):Closure)) =
          ∑ i ∈ range k, (r.coeff (k-i):Closure) * (∑ x ∈ S, x^(i+1)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => (r.coeff (k-i):Closure) *
          (∑ x ∈ S, x^(i+1))) k]
        apply sum_congr rfl
        intro i _
        rw [ih (i.val+1) (by omega)]
      rw [sum]
      change _ = ∑ z ∈ S, z^(k+1)
      linear_combination -eq

end BitRace.PowerClass.Scalar


/-! Evaluate integer traces by cyclic convolution. At most h
coefficients are used at any one power, since X^h=1 at each root. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
open scoped Classical
variable {n h t j : ℕ}

noncomputable def folded (n h t j : ℕ) :=
  probe n h t ^ j %ₘ (X^h - C (1:ℤ))

noncomputable def moment (n h t j : ℕ) :=
  ∑ i ∈ range h, (folded n h t j).coeff i * cycloTrace h i

theorem narrow (pos : 0 < h) (n t j : ℕ) : (folded n h t j).natDegree < h := by
  have ne : (X^(h:ℕ)-C (1:ℤ)) ≠ 1 := by
    intro e
    have d := congrArg natDegree e
    rw [natDegree_X_pow_sub_C,natDegree_one] at d
    omega
  exact (natDegree_modByMonic_lt _ (monic_X_pow_sub_C _ pos.ne') ne).trans_eq
    (natDegree_X_pow_sub_C _)

theorem update (n h t j : ℕ) (pos : 0 < h) :
    folded n h t (j+1) = (folded n h t j*probe n h t)%ₘ (X^h-C 1) := by
  rw [folded,folded,pow_succ]
  apply modByMonic_eq_of_dvd_sub (monic_X_pow_sub_C _ pos.ne')
  rw [← sub_mul,modByMonic_eq_sub_mul_div,sub_sub_cancel]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem moment_value (pos : 0 < h) (n t j : ℕ) :
    (moment n h t j:Closure) =
      ∑ z ∈ primitiveRoots h Closure, ((LocalNorm.reduce Closure (probe n h t)).eval z)^j := by
  rw [moment,Int.cast_sum]
  simp_rw [Int.cast_mul,traces pos,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  have root := (mem_primitiveRoots pos).mp hz
  have e : (LocalNorm.reduce Closure (folded n h t j)).eval z =
      ((LocalNorm.reduce Closure (probe n h t)).eval z)^j := by
    rw [folded,modByMonic_eq_sub_mul_div]
    simp [LocalNorm.reduce,root.pow_eq_one]
  rw [← e,LocalNorm.reduce,eval_eq_sum_range' (n := h)
    (natDegree_map_le.trans_lt (narrow pos n t j))]
  simp only [coeff_map,Int.coe_castRingHom]

theorem count_price (pos : 0 < h) (cop : n.Coprime h) (t j : ℕ) :
    (moment n h t j:Closure) = (period n h:Closure)*
      ∑ U ∈ classes Closure n h, price t U ^ j := by
  have into (x) (m : x ∈ primitiveRoots h Closure) : walk n h x ∈ classes Closure n h :=
    mem_image_of_mem _ m
  rw [moment_value pos,← sum_fiberwise_of_maps_to into,Finset.mul_sum]
  apply sum_congr rfl
  intro U mem
  have data := one_class pos cop mem
  have num : ((primitiveRoots h Closure).filter (fun x => walk n h x = U)).card = period n h := by
    rw [data.1,data.2]
  rw [← num,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro y hy
  obtain ⟨m,e⟩ := mem_filter.mp hy
  rw [single t n pos ((mem_primitiveRoots pos).mp m),e]

end BitRace.PowerClass.Scalar


/-! A triangular system reconstructs the coefficients from the
first m cyclic powers where d*m=phi(h). All weighted sums are
integer identities and admit exact division, or modular solution
when the diagonal factors are units. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
open scoped Classical
variable {Q : ℤ[X]} {n h t j : ℕ}

theorem series (pos : 0 < h) (cop : n.Coprime h) (ok : Resolvent n h t Q) (j : ℕ) :
    (Q.reverse.coeff j:Closure) = (front (classes Closure n h) (price t)).coeff j := by
  rw [← back_coeff,mapped_form pos cop ok,quotient,backwards]

theorem weighted (pos : 0 < h) (cop : n.Coprime h) (ok : Resolvent n h t Q) (j : ℕ) :
    Q.reverse.coeff (j+1)*((period n h:ℤ)*((j:ℤ)+1)) =
      -∑ i ∈ range (j+1), Q.reverse.coeff (j-i)*moment n h t (i+1) := by
  apply Int.cast_injective (α := Closure)
  push_cast
  simp_rw [series pos cop ok,count_price pos cop]
  have r := newton (classes Closure n h) (price t) j
  rw [mul_left_comm, r, mul_neg,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem values_exact (pos : 0 < h) (cop : n.Coprime h) (ok : Resolvent n h t Q) (j : ℕ) :
    Q.reverse.coeff (j+1) =
      (-(∑ i ∈ range (j+1), Q.reverse.coeff (j-i)*moment n h t (i+1))) /
        ((period n h:ℤ)*((j:ℤ)+1)) := by
  have hd := live pos cop
  rw [← weighted pos cop ok,Int.mul_ediv_cancel _ (by positivity)]

theorem starts (ok : Resolvent n h t Q) : Q.reverse.coeff 0 = 1 := by
  rw [coeff_reverse,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree,ok.1.leadingCoeff]

end BitRace.PowerClass.Scalar

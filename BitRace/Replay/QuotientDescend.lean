import BitRace.ScalarRace

/-! A product with one factor per orbit over any splitting field.
All members of a single orbit contribute the same evaluation. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] {n h : ℕ} {z : K}

noncomputable def classes (K : Type) [Field K] (n h : ℕ) :=
  (primitiveRoots h K).image (walk n h)

noncomputable def price (t : ℕ) (U : Finset K) := ∏ y ∈ U, ((t:K)-y)

noncomputable def quotient (K : Type) [Field K] (n h t : ℕ) : K[X] :=
  ∏ U ∈ classes K n h, (X-C (price t U))

theorem one_class (pos : 0 < h) (cop : n.Coprime h) {U : Finset K}
    (mem : U ∈ classes K n h) :
    (primitiveRoots h K).filter (fun x => walk n h x = U) = U ∧ U.card = period n h := by
  obtain ⟨x,hit,rfl⟩ := mem_image.mp mem
  have root := (mem_primitiveRoots pos).mp hit
  refine ⟨?_,length n pos root⟩
  ext y
  rw [mem_filter]
  exact ⟨fun e => e.2 ▸ here pos cop y,fun hy =>
    ⟨inside pos cop root hy,shared pos cop root hy⟩⟩

theorem single (t n : ℕ) (pos : 0 < h) (root : IsPrimitiveRoot z h) :
    (LocalNorm.reduce K (probe n h t)).eval z = price t (walk n h z) := by
  rw [evaluate n t pos root,label,eval_prod]
  simp [price]

theorem product (t : ℕ) (pos : 0 < h) (cop : n.Coprime h)
    (root : IsPrimitiveRoot z h) :
    LocalNorm.reduce K (LocalNorm.equation h (probe n h t)) =
      quotient K n h t ^ period n h := by
  have into (x) (m : x ∈ primitiveRoots h K) : walk n h x ∈ classes K n h :=
    mem_image_of_mem _ m
  rw [LocalNorm.spread _ root,← prod_fiberwise_of_maps_to into,quotient,← Finset.prod_pow]
  apply prod_congr rfl
  intro U mem
  have data := one_class pos cop mem
  have num : ((primitiveRoots h K).filter (fun x => walk n h x = U)).card = period n h := by
    rw [data.1,data.2]
  rw [← num,← prod_const]
  apply prod_congr rfl
  intro y hy
  obtain ⟨m,e⟩ := mem_filter.mp hy
  rw [single t n pos ((mem_primitiveRoots pos).mp m),e]

theorem quotient_monic (K : Type) [Field K] (n h t : ℕ) : (quotient K n h t).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem quotient_degree (t : ℕ) (pos : 0 < h) (cop : n.Coprime h)
    (root : IsPrimitiveRoot z h) :
    (quotient K n h t).natDegree * period n h = h.totient := by
  have id := congrArg Polynomial.natDegree (product t pos cop root)
  rw [natDegree_pow,LocalNorm.spread _ root,natDegree_prod_of_monic _ _
    (fun _ _ => monic_X_sub_C _)] at id
  simpa [natDegree_X_sub_C,root.card_primitiveRoots,mul_comm] using id.symm

end BitRace.PowerClass.Scalar


/-! The orbit product descends to the integers. Monic d-th
roots are unique, and the resulting rational coefficients are integral. -/
namespace BitRace.PowerClass.Scalar
open Polynomial
open scoped Classical
variable {K : Type} [Field K] [IsAlgClosed K] {d : ℕ}

theorem unique_root {P Q : K[X]} (hp : P.Monic) (hq : Q.Monic)
    (pos : 0 < d) (eq : P^d = Q^d) : P = Q := by
  have roots : P.roots = Q.roots := by
    have e := congrArg Polynomial.roots eq
    rw [roots_pow,roots_pow] at e
    ext x
    have count := congrArg (Multiset.count x) e
    rw [Multiset.count_nsmul,Multiset.count_nsmul] at count
    exact Nat.eq_of_mul_eq_mul_left pos count
  exact ((IsAlgClosed.splits P).eq_prod_roots_of_monic hp).trans
    (by rw [roots,← (IsAlgClosed.splits Q).eq_prod_roots_of_monic hq])

abbrev Closure := AlgebraicClosure ℚ

theorem rational {R : ℤ[X]} {Q : Closure[X]} (hq : Q.Monic)
    (pos : 0 < d) (eq : Q^d = LocalNorm.reduce Closure R) :
    ∃ P : ℚ[X], P.Monic ∧ P^d = LocalNorm.reduce ℚ R := by
  let m := algebraMap ℚ Closure
  have fixed (g : Closure ≃ₐ[ℚ] Closure) :
      Q.map g.toRingEquiv.toRingHom = Q := by
    let φ := g.toRingEquiv.toRingHom
    have e : φ.comp (Int.castRingHom Closure) = Int.castRingHom Closure := Subsingleton.elim _ _
    apply unique_root (hq.map φ) hq pos
    rw [← Polynomial.map_pow,eq,LocalNorm.reduce,Polynomial.map_map,e]
  have lifts : Q ∈ Polynomial.lifts m := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (Q.coeff i)).mpr
    intro g
    have h := congrArg (fun p : Closure[X] => p.coeff i) (fixed g)
    rw [coeff_map] at h
    exact h
  obtain ⟨P,hP⟩ := (Polynomial.mem_lifts _).mp lifts
  refine ⟨P,monic_of_injective m.injective (by rwa [hP]),?_⟩
  apply Polynomial.map_injective m m.injective
  have same : m.comp (Int.castRingHom ℚ) = Int.castRingHom Closure := Subsingleton.elim _ _
  rw [Polynomial.map_pow,hP,eq,LocalNorm.reduce,LocalNorm.reduce,Polynomial.map_map,same]

theorem integral {R : ℤ[X]} {Q : Closure[X]} (hq : Q.Monic)
    (pos : 0 < d) (eq : Q^d = LocalNorm.reduce Closure R) :
    ∃ P : ℤ[X], P.Monic ∧ P^d = R := by
  obtain ⟨G,g,eg⟩ := rational hq pos eq
  let m := algebraMap ℤ ℚ
  have inj : Function.Injective m := by exact Int.cast_injective
  have e : G^d = R.map m := eg
  have monic : R.Monic := monic_of_injective inj (e ▸ g.pow d)
  have dv : G ∣ R.map m := e ▸ dvd_pow_self _ pos.ne'
  have lifts : G ∈ Polynomial.lifts m := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    exact IsIntegrallyClosed.algebraMap_eq_of_integral (isIntegral_coeff_of_dvd R G monic g dv i)
  obtain ⟨P,hP⟩ := (Polynomial.mem_lifts _).mp lifts
  refine ⟨P,monic_of_injective inj (by rwa [hP]),?_⟩
  apply Polynomial.map_injective m inj
  rw [Polynomial.map_pow,hP,e]

end BitRace.PowerClass.Scalar

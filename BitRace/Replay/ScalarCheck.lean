import BitRace.Replay.ScalarPoly

/-! Detect a nonempty zero set of prescribed maximum size using
only two coefficients of the resultant over the input ring. -/
namespace BitRace.PowerClass.Scalar
open Finset Polynomial
open scoped Classical
variable {K : Type} [Field K] {S : Finset K} {g : K → K} {d : ℕ}

noncomputable def zeros (S : Finset K) (g : K → K) := S.filter (fun x => g x = 0)

theorem decompose (S : Finset K) (g : K → K) :
    LocalNorm.values S g = X^(zeros S g).card *
      LocalNorm.values (S.filter fun x => g x ≠ 0) g := by
  have eq : (∏ x ∈ zeros S g, (X-C (g x))) = (X : K[X])^(zeros S g).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2,map_zero,sub_zero]
  rw [← eq,LocalNorm.values,LocalNorm.values,zeros]
  exact (prod_filter_mul_prod_filter_not S (fun x => g x = 0) (fun x => X-C (g x))).symm

theorem at_most (nz : (LocalNorm.values S g).coeff d ≠ 0) : (zeros S g).card ≤ d := by
  by_contra too_many
  rw [decompose,coeff_X_pow_mul',ite_eq_right too_many] at nz
  contradiction

theorem right_count (hi : 0 < d) (size : (zeros S g).card = d) :
    (LocalNorm.values S g).coeff 0 = 0 ∧ (LocalNorm.values S g).coeff d ≠ 0 := by
  rw [decompose,size,coeff_X_pow_mul',ite_eq_right (by omega : ¬ d ≤ 0),coeff_X_pow_mul',
    ite_eq_left le_rfl,Nat.sub_self]
  refine ⟨rfl,?_⟩
  rw [Ne,LocalNorm.at_zero]
  rintro ⟨x,hx,eq⟩
  exact (mem_filter.mp hx).2 eq

end BitRace.PowerClass.Scalar


/-! Fixed elements of Frobenius can be represented by a single
natural number below the input. -/
namespace BitRace.PowerClass.Scalar
open Finset Polynomial
open scoped Classical
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
theorem cast_one {i j : ℕ} (hi : i < p) (hj : j < p) (h : (i:K) = j) : i=j := by
  have div : (p:ℤ) ∣ (j:ℤ) - (i:ℤ) := by
    rw [← CharP.intCast_eq_zero_iff K p,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      h,sub_self]
  exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr div)).eq_of_lt_of_lt hi hj

theorem fixed {z : K} (h : z^p=z) : ∃ c : ℕ, c < p ∧ z = c := by
  have prime : p.Prime := Fact.out
  let f : K[X] := X^p-X
  have nz : f ≠ 0 := X_pow_sub_X_ne_zero prime.one_lt
  let S := (range p).image (fun i : ℕ => (i:K))
  have count : S.card = p := by
    unfold S
    rw [card_image_of_injOn,card_range]
    exact fun _ a _ b e => cast_one (mem_range.mp a) (mem_range.mp b) e
  have sub : S ⊆ f.roots.toFinset := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
    unfold f
    rw [eval_sub,eval_pow,eval_X,sub_eq_zero,← frobenius_def,map_natCast]
  have deg : f.natDegree ≤ p := (natDegree_sub_le _ _).trans
    (by rw [natDegree_X_pow,natDegree_X];have := prime.one_lt;omega)
  have same : S = f.roots.toFinset := eq_of_subset_of_card_le sub
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg.trans_eq count.symm)))
  have hit : z ∈ S := by
    rw [same,Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
    unfold f
    rw [eval_sub,eval_pow,eval_X,h,sub_self]
  obtain ⟨i,hi,e⟩ := mem_image.mp hit
  exact ⟨i,mem_range.mp hi,e.symm⟩

end BitRace.PowerClass.Scalar


/-! A single scalar is checked against
a public evaluation point by testing two integer coefficients. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
open scoped Classical

def Accept (n h t c : ℕ) :=
  1 < h ∧ n.Coprime h ∧ c < n ∧
  (n:ℤ) ∣ (LocalNorm.equation h (line n h t c)).coeff 0 ∧
    n.Coprime ((LocalNorm.equation h (line n h t c)).coeff (period n h)).natAbs

variable {n p h t c : ℕ} {K : Type} [Field K]

theorem orbit_zero (pos : 0 < h) (cop : n.Coprime h) {z : K}
    (root : IsPrimitiveRoot z h) (hit : (LocalNorm.reduce K (line n h t c)).eval z = 0) :
    walk n h z ⊆ zeros (primitiveRoots h K)
        (fun x => (LocalNorm.reduce K (line n h t c)).eval x) := by
  intro y hy
  have mem := inside pos cop root hy
  refine mem_filter.mpr ⟨mem,?_⟩
  rw [eq_test n t c pos ((mem_primitiveRoots pos).mp mem),label,shared pos cop root hy]
  exact (eq_test n t c pos root).mp hit

theorem isolate [Fact p.Prime] [CharP K p] (pr : p.Prime) (dv : p ∣ n)
    (ok : Accept n h t c) {u : K} (root : IsPrimitiveRoot u h) :
    Orbit n h p := by
  obtain ⟨hi,cop,_,a,b⟩ := ok
  have pos : 0 < h := by omega
  let f := line n h t c
  let d := period n h
  let S := primitiveRoots h K
  let g (x : K) := (LocalNorm.reduce K f).eval x
  have eq : LocalNorm.values S g = LocalNorm.reduce K (LocalNorm.equation h f) :=
    (LocalNorm.spread _ root).symm
  have zero : (LocalNorm.values S g).coeff 0 = 0 := by
    rw [eq,LocalNorm.reduce,coeff_map,Int.coe_castRingHom,CharP.intCast_eq_zero_iff K p]
    exact (Int.natCast_dvd_natCast.mpr dv).trans a
  have unit : (LocalNorm.values S g).coeff d ≠ 0 := by
    rw [eq,LocalNorm.reduce,coeff_map,Int.coe_castRingHom,Ne,CharP.intCast_eq_zero_iff K p,
      Int.natCast_dvd]
    exact pr.coprime_iff_not_dvd.mp (b.of_dvd_left dv)
  obtain ⟨z,mem,hz⟩ := (LocalNorm.at_zero S g).mp zero
  have rt := (mem_primitiveRoots pos).mp mem
  have full : walk n h z = zeros S g :=
    eq_of_subset_of_card_le (orbit_zero pos cop rt hz)
      ((at_most unit).trans_eq (length n pos rt).symm)
  have hit : z^p ∈ walk n h z := by
    rw [full]
    refine mem_filter.mpr ⟨(mem_primitiveRoots pos).mpr (rt.pow_of_coprime p (cop.of_dvd_left dv)),?_⟩
    exact (LocalNorm.stable f z).trans (by rw [show (LocalNorm.reduce K f).eval z = 0 from hz,
      zero_pow pr.ne_zero])
  obtain ⟨i,hi,e⟩ := mem_image.mp hit
  exact ⟨i,mem_range.mp hi,(primitive pos rt _ _).mp e.symm⟩

theorem constrain (ok : Accept n h t c) : Restricts n h := by
  refine ⟨ok.1,ok.2.1,?_⟩
  intro p pr dv
  let : Fact p.Prime := ⟨pr⟩
  let K := AlgebraicClosure (ZMod p)
  let : NeZero (h:K) := ⟨by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact pr.coprime_iff_not_dvd.mp (ok.2.1.of_dvd_left dv)⟩
  obtain ⟨z,rt⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K h
  exact isolate pr dv ok rt

end BitRace.PowerClass.Scalar

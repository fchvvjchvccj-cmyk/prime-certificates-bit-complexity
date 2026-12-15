import BitRace.Replay.ScalarCheck

/-! One evaluation point separates all primitive-root orbits,
apart from a bounded set of field elements. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] {p n h : ℕ} {z x : K}

noncomputable def bad (K : Type) [Field K] (n h : ℕ) : Finset K :=
  (primitiveRoots h K).biUnion fun z => (primitiveRoots h K).biUnion fun x =>
    ((label n h z - label n h x).roots.toFinset)

theorem degree (pos : 0 < h) (hz : IsPrimitiveRoot z h) (n : ℕ) :
    (label n h z).natDegree = period n h := by
  rw [label,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,length n pos hz]

theorem bound (pos : 1 < h) (cop : n.Coprime h) (hz : IsPrimitiveRoot z h) :
    (bad K n h).card ≤ h^3 := by
  let S := primitiveRoots h K
  have c : S.card ≤ h := hz.card_primitiveRoots.trans_le (Nat.totient_le h)
  have hi : 0 < h := by omega
  have d : period n h ≤ h :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr hi)
      ((returns hi cop).mpr (Nat.ModEq.pow_totient cop))).trans (Nat.totient_le h)
  have one (u v : K) (hu : u ∈ S) (hv : v ∈ S) :
      (label n h u-label n h v).roots.toFinset.card ≤ h := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le _ _).trans ?_))
    rw [degree hi ((mem_primitiveRoots hi).mp hu),degree hi ((mem_primitiveRoots hi).mp hv)]
    exact max_le d d
  let hits (u v : K) := (label n h u-label n h v).roots.toFinset
  have row (u : K) (hu : u ∈ S) : (S.biUnion (hits u)).card ≤ h*h := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_card_nsmul _ _ h (fun v hv => one u v hu hv)).trans
      (by rw [smul_eq_mul];exact Nat.mul_le_mul_right _ c)
  refine card_biUnion_le.trans ?_
  refine (sum_le_card_nsmul S _ (h*h) row).trans ?_
  rw [smul_eq_mul]
  exact (Nat.mul_le_mul_right _ c).trans_eq (by ring)

theorem holds (n h : ℕ) (y z : K) :
    (label n h z).eval y = 0 ↔ y ∈ walk n h z := by
  rw [label,eval_prod,prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem separates {t : K} (pos : 0 < h) (cop : n.Coprime h) (hz : IsPrimitiveRoot z h)
    (hx : IsPrimitiveRoot x h) (good : t ∉ bad K n h)
    (agree : (label n h z).eval t = (label n h x).eval t) :
    x ∈ walk n h z := by
  by_contra different
  have no : label n h z - label n h x ≠ 0 := by
    intro zero
    have eq := sub_eq_zero.mp zero
    apply different
    rw [← holds,eq,holds]
    exact here pos cop _
  apply good
  apply mem_biUnion.mpr
  refine ⟨z,(mem_primitiveRoots pos).mpr hz,mem_biUnion.mpr
    ⟨x,(mem_primitiveRoots pos).mpr hx,?_⟩⟩
  rw [Multiset.mem_toFinset,mem_roots no,IsRoot.def,eval_sub,sub_eq_zero]
  exact agree

end BitRace.PowerClass.Scalar


/-! On a prime, every orbit gives one scalar that passes the two
coefficient test when the common evaluation point separates orbits. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] {p h t : ℕ} [Fact p.Prime] [CharP K p] {z : K}

theorem integer_value (pos : 0 < h) (cop : p.Coprime h) (rt : IsPrimitiveRoot z h)
    (t : ℕ) : ∃ c < p, (label p h z).eval (t:K) = c := by
  have mem : z^p ∈ walk p h z := by simpa using step_in 1 pos cop rt
  have next := (mem_primitiveRoots pos).mp (inside pos cop rt mem)
  have same : label p h (z^p) = label p h z := by rw [label,shared pos cop rt mem,label]
  apply fixed
  rw [← evaluate p t pos rt,← LocalNorm.stable (probe p h t) z,
    evaluate p t pos next,same,evaluate p t pos rt]

theorem certify (high : 1 < h) (cop : p.Coprime h) (rt : IsPrimitiveRoot z h)
    (good : (t:K) ∉ bad K p h) :
    ∃ c < p, (label p h z).eval (t:K) = c ∧ Accept p h t c := by
  have pos : 0 < h := by omega
  obtain ⟨c,lo,value⟩ := integer_value pos cop rt t
  let f := line p h t c
  let g (x : K) := (LocalNorm.reduce K f).eval x
  let S := primitiveRoots h K
  have hit : g z = 0 := (eq_test p t c pos rt).mpr value
  have eq : zeros S g = walk p h z := by
    apply Subset.antisymm _ (orbit_zero pos cop rt hit)
    intro y hy
    obtain ⟨mem,zero⟩ := mem_filter.mp hy
    have root := (mem_primitiveRoots pos).mp mem
    exact separates pos cop rt root good (value.trans ((eq_test p t c pos root).mp zero).symm)
  have pair := right_count (S := S) (g := g) (live pos cop)
    ((congrArg Finset.card eq).trans (length p pos rt))
  have ident : LocalNorm.values S g = LocalNorm.reduce K (LocalNorm.equation h f) :=
    (LocalNorm.spread _ rt).symm
  rw [ident,LocalNorm.reduce,coeff_map,coeff_map,Int.coe_castRingHom,CharP.intCast_eq_zero_iff K p,
    Ne,CharP.intCast_eq_zero_iff K p] at pair
  exact ⟨c,lo,value,high,cop,lo,pair.1,(Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (by rw [← Int.natCast_dvd];exact pair.2)⟩

theorem exists_root (cop : p.Coprime h) [IsAlgClosed K] :
    ∃ z : K, IsPrimitiveRoot z h := by
  let : NeZero (h:K) := ⟨by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp cop⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot K h

end BitRace.PowerClass.Scalar

import BitRace.CentredRace

/-! A public polynomial product evaluated at a primitive root
computes a scalar label for the entire power orbit. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] {z y : K} {n h : ℕ}

noncomputable def walk (n h : ℕ) (z : K) : Finset K :=
  (range (period n h)).image fun i : ℕ => z^(n^i)

noncomputable def label (n h : ℕ) (z : K) : K[X] :=
  ∏ x ∈ walk n h z, (X-C x)

noncomputable def probe (n h t : ℕ) : ℤ[X] :=
  ∏ i ∈ range (period n h), (C (t:ℤ) - X^(n^i%h))

noncomputable def line (n h t c : ℕ) : ℤ[X] := probe n h t-C (c:ℤ)

theorem injective (n : ℕ) (pos : 0 < h) (hz : IsPrimitiveRoot z h) :
    Set.InjOn (fun i : ℕ => z^(n^i)) ↑(range (period n h)) :=
  fun _ a _ b eq => different pos hz (mem_range.mp a) (mem_range.mp b) eq

theorem length (n : ℕ) (pos : 0 < h) (hz : IsPrimitiveRoot z h) :
    (walk n h z).card = period n h :=
  (card_image_of_injOn (injective n pos hz)).trans (card_range _)

theorem step_in (i : ℕ) (pos : 0 < h) (cop : n.Coprime h) (hz : IsPrimitiveRoot z h) :
    z^(n^i) ∈ walk n h z := by
  refine mem_image.mpr ⟨i%period n h,mem_range.mpr (Nat.mod_lt _ (live pos cop)),?_⟩
  exact (primitive pos hz _ _).mpr ((periodic pos cop).mpr (Nat.mod_modEq _ _))

theorem inside (pos : 0 < h) (cop : n.Coprime h) (hz : IsPrimitiveRoot z h) :
    walk n h z ⊆ primitiveRoots h K := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (mem_primitiveRoots pos).mpr (hz.pow_of_coprime _ (cop.pow_left i))

theorem here (pos : 0 < h) (cop : n.Coprime h) (z : K) : z ∈ walk n h z := by
  refine mem_image.mpr ⟨0,mem_range.mpr (live pos cop),by simp⟩

theorem shared (pos : 0 < h) (cop : n.Coprime h) (hz : IsPrimitiveRoot z h)
    (hy : y ∈ walk n h z) : walk n h y = walk n h z := by
  have yr := (mem_primitiveRoots pos).mp (inside pos cop hz hy)
  refine eq_of_subset_of_card_le ?_ (by rw [length n pos hz,length n pos yr])
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  rw [← pow_mul,← pow_add]
  exact step_in _ pos cop hz

theorem evaluate (n t : ℕ) (pos : 0 < h) (hz : IsPrimitiveRoot z h) :
    (LocalNorm.reduce K (probe n h t)).eval z = (label n h z).eval (t:K) := by
  rw [probe,LocalNorm.reduce,Polynomial.map_prod,eval_prod,label,eval_prod,walk,
    prod_image (injective n pos hz)]
  apply prod_congr rfl
  intro i _
  simp only [Polynomial.map_sub,map_C,Polynomial.map_pow,map_X,eval_sub,eval_C,eval_pow,
    eval_X,Int.coe_castRingHom,Int.cast_natCast]
  rw [(primitive pos hz _ _).mpr (Nat.mod_modEq (n^i) h)]

theorem eq_test (n t c : ℕ) (pos : 0 < h) (hz : IsPrimitiveRoot z h) :
    (LocalNorm.reduce K (line n h t c)).eval z = 0 ↔ (label n h z).eval (t:K) = c := by
  rw [line,LocalNorm.reduce,Polynomial.map_sub,map_C,eval_sub,eval_C,sub_eq_zero,
    Int.coe_castRingHom]
  change (LocalNorm.reduce K (probe n h t)).eval z = ((c:ℤ):K) ↔ _
  rw [Int.cast_natCast,evaluate n t pos hz]

end BitRace.PowerClass.Scalar

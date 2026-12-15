import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
Three-division diamonds, linear part only.
The isotropic steps work over the torsion field, in particular over three
elements. The last three statements separately concern pairings with
nonzero scalar three. No geometric quotient, curve supply or clock is assumed
to follow from these linear statements.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Diamond

open LinearMap (BilinForm)
open Module

variable {F V W X Y : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

noncomputable def fill (B : BilinForm F V) (K U : Submodule F V) :=
  U ⊔ (K ⊓ B.orthogonal U)

theorem dualJoin (B : BilinForm F V) (U W₀ : Submodule F V) :
    B.orthogonal (U ⊔ W₀) = B.orthogonal U ⊓ B.orthogonal W₀ :=
  Submodule.orthogonalBilin_sup (B := B) U W₀

theorem selfDual [FiniteDimensional F V] {B : BilinForm F V}
    (nd : B.Nondegenerate) (sym : B.IsRefl)
    {K U : Submodule F V} (lag : B.orthogonal K = K) (iso : U ≤ B.orthogonal U) :
    B.orthogonal (fill B K U) = fill B K U := by
  have e : B.orthogonal (U ⊔ K) = K ⊓ B.orthogonal U := by
    rw [dualJoin,lag,inf_comm]
  have d : B.orthogonal (K ⊓ B.orthogonal U) = U ⊔ K := by
    rw [← e]
    exact LinearMap.BilinForm.orthogonal_orthogonal nd sym _
  unfold fill
  rw [dualJoin,d]
  exact (inf_comm _ _).trans (sup_inf_assoc_of_le K iso)

theorem halfRank [FiniteDimensional F V] {B : BilinForm F V}
    (nd : B.Nondegenerate) (sym : B.IsRefl)
    {K U : Submodule F V} (lag : B.orthogonal K = K) (iso : U ≤ B.orthogonal U) :
    finrank F (fill B K U) + finrank F (fill B K U) = finrank F V := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal sym (fill B K U)
  rw [selfDual nd sym lag iso,LinearMap.BilinForm.orthogonal_top_eq_bot nd,
    inf_bot_eq,finrank_bot,add_zero] at h
  exact h

theorem joint [FiniteDimensional F V] {B : BilinForm F V}
    (nd : B.Nondegenerate) (sym : B.IsRefl)
    {K U T : Submodule F V} (lag : B.orthogonal K = K)
    (iu : U ≤ B.orthogonal U) (it : T ≤ B.orthogonal T) (cross : T ≤ B.orthogonal U) :
    B.orthogonal (fill B K (U ⊔ T)) = fill B K (U ⊔ T) ∧
      U ≤ fill B K (U ⊔ T) ∧ T ≤ fill B K (U ⊔ T) := by
  have rev : U ≤ B.orthogonal T := fun x hx y hy => sym _ _ (cross hy x hx)
  have both : U ⊔ T ≤ B.orthogonal (U ⊔ T) := by
    rw [dualJoin]
    exact sup_le (le_inf iu rev) (le_inf cross it)
  have low : U ⊔ T ≤ fill B K (U ⊔ T) := le_sup_left
  exact ⟨selfDual nd sym lag both,le_trans le_sup_left low,le_trans le_sup_right low⟩

theorem equivariant {B : BilinForm F V} {K U : Submodule F V} (g r : V →ₗ[F] V)
    (adj : ∀ x y, B x (g y) = B (r x) y)
    (kg : K.map g ≤ K) (ug : U.map g ≤ U) (ur : U.map r ≤ U) :
    (fill B K U).map g ≤ fill B K U := by
  unfold fill
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  refine Submodule.mem_sup.mpr ⟨g x,ug ⟨x,hx,rfl⟩,g y,⟨kg ⟨y,hy.1,rfl⟩,?_⟩,rfl⟩
  intro a ha
  rw [adj]
  exact hy.2 _ (ur ⟨a,ha,rfl⟩)

/-- One forward step, carrying a prescribed backwards image as well. -/
theorem advance [FiniteDimensional F W] {B : BilinForm F V} {C : BilinForm F W}
    (nd : C.Nondegenerate) (sym : C.IsRefl)
    (f : V →ₗ[F] W) (r : W →ₗ[F] V)
    (adj : ∀ x y, C (f x) y = B x (r y)) (flat : ∀ x y, C (f x) (f y) = 0)
    {H : Submodule F V} {K T : Submodule F W}
    (prev : B.orthogonal H = H) (lag : C.orthogonal K = K)
    (it : T ≤ C.orthogonal T) (back : T.map r ≤ H) :
    ∃ L : Submodule F W, C.orthogonal L = L ∧ H.map f ≤ L ∧ T ≤ L := by
  have iu : H.map f ≤ C.orthogonal (H.map f) := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
    exact flat y x
  have cross : T ≤ C.orthogonal (H.map f) := by
    rintro x hx _ ⟨y,hy,rfl⟩
    rw [adj]
    have hr : r x ∈ B.orthogonal H := by
      rw [prev]
      exact back ⟨x,hx,rfl⟩
    exact hr y hy
  exact ⟨_,joint nd sym lag iu it cross⟩

theorem pairScale {B : BilinForm F V} {C : BilinForm F W}
    (nz : (3 : F) ≠ 0) {q : V →ₗ[F] W}
    (sq : ∀ x y, C (q x) (q y) = 3 * B x y)
    {x y : V} {a b : W} (hx : q x = (3 : F) • a) (hy : q y = (3 : F) • b) :
    B x y = 3 * C a b := by
  have e := sq x y
  rw [hx,hy,LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right] at e
  exact mul_left_cancel₀ nz e.symm

theorem restore {B : BilinForm F V} {C : BilinForm F W} {A : BilinForm F X}
    (nz : (3 : F) ≠ 0) {q : V →ₗ[F] W}
    (sq : ∀ x y, C (q x) (q y) = 3 * B x y)
    {v : X →ₗ[F] V} {u : X →ₗ[F] W} (a : F)
    (norm : ∀ x y, B (v x) (v y) = 3 * (a * A x y))
    (lift : ∀ x, q (v x) = (3 : F) • u x) :
    ∀ x y, C (u x) (u y) = a * A x y := by
  intro x y
  exact mul_left_cancel₀ nz ((pairScale nz sq (lift x) (lift y)).symm.trans (norm x y))

/-- The projection equals three times its transported projection. -/
theorem descent {B : BilinForm F V} {C : BilinForm F W} {A : BilinForm F Y}
    (nz : (3 : F) ≠ 0) (nd : A.Nondegenerate) {q : V →ₗ[F] W}
    (sq : ∀ x y, C (q x) (q y) = 3 * B x y)
    {v : X →ₗ[F] V} {u : X →ₗ[F] W}
    {w : Y →ₗ[F] V} {t : Y →ₗ[F] W}
    {p : V →ₗ[F] Y} {r : W →ₗ[F] Y}
    (adj : ∀ x y, A (p x) y = B x (w y)) (adj' : ∀ x y, A (r x) y = C x (t y))
    (front : ∀ x, q (v x) = (3 : F) • u x) (back : ∀ y, q (w y) = (3 : F) • t y) :
    ∀ x, p (v x) = (3 : F) • r (u x) := by
  intro x
  apply sub_eq_zero.mp
  apply nd.1
  intro y
  rw [LinearMap.BilinForm.sub_left,LinearMap.BilinForm.smul_left,adj,adj',sub_eq_zero]
  exact pairScale nz sq (front x) (back y)

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Diamond

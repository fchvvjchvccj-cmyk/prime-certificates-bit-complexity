import BitRace.Replay.DivisorMean

/-! 在同阶类中相乘。允许整数积超过模数，额外记录商即可。
    约数上限只要求在原集合内成立。 -/

namespace BitRace.ShortOrder.Triples

open Finset
open scoped Pointwise

variable {p d H J B C Q : ℕ} {A F : Finset ℕ} {c z : ZMod p}

structure Light (p d H B : ℕ) (c : ZMod p) (A : Finset ℕ) : Prop where
  small : ∀ x ∈ A, 0 < x ∧ x < H
  tax : ∀ x ∈ A, x.divisors.card ≤ B
  root : ∀ x ∈ A, ((x : ZMod p)*c)^d = 1

theorem Light.mul (h : Light p d H B c A) (g : Light p d J C z F) :
    Light p d (H*J) (B*C) (c*z) (A*F) := by
  constructor
  · intro m hm
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hm
    obtain ⟨x₁,x₂⟩ := h.small _ hx
    obtain ⟨y₁,y₂⟩ := g.small _ hy
    exact ⟨Nat.mul_pos x₁ y₁,
      (Nat.mul_lt_mul_of_pos_right x₂ y₁).trans_le (Nat.mul_le_mul_left _ y₂.le)⟩
  · intro m hm
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hm
    rw [Nat.divisors_mul]
    exact card_mul_le.trans (Nat.mul_le_mul (h.tax _ hx) (g.tax _ hy))
  · intro m hm
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hm
    rw [Nat.cast_mul,mul_mul_mul_comm,mul_pow,h.root _ hx,g.root _ hy,one_mul]

theorem Light.growth (h : Light p d H B c A) (g : Light p d J C z F) :
    A.card*F.card ≤ B*C*(A*F).card := by
  have hg := h.mul g
  rw [← card_product,Finset.mul_def]
  apply card_le_mul_card_image (f := fun m : ℕ × ℕ => m.1*m.2)
  intro m hm
  have mem : m ∈ A*F := by rw [Finset.mul_def]; exact hm
  apply le_trans _ (hg.tax _ mem)
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ hxy
    have eq : x*y = m := (mem_filter.mp hxy).2
    exact Nat.mem_divisors.mpr ⟨⟨y,eq.symm⟩,(hg.small _ mem).1.ne'⟩
  · rintro ⟨x,y⟩ hx ⟨x',y'⟩ hy eq
    change x = x' at eq
    subst x'
    obtain ⟨pair,e⟩ := mem_filter.mp hx
    have h₁ := (h.small x (mem_product.mp pair).1).1
    exact Prod.ext rfl (Nat.mul_left_cancel h₁ (e.trans (mem_filter.mp hy).2.symm))

/-- 同一商下，将整数积投到至多 d 个根，公共的非零缩放不影响注入性。 -/
theorem Light.residues (h : Light p d H B c A) (hp : p.Prime) (hd : 0 < d)
    (hc : c ≠ 0) (fit : H ≤ Q*p) : A.card ≤ Q*d := by
  let : Fact p.Prime := ⟨hp⟩
  let R := A.image fun x : ℕ => (x : ZMod p)*c
  have count : R.card ≤ d := by
    by_contra! hi
    have eq : (Polynomial.X^d : Polynomial (ZMod p)) = 1 := by
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (Subtype.val_injective (p := (· ∈ R)))
      · intro x
        obtain ⟨y,hy,ey⟩ := mem_image.mp x.property
        simpa [← ey] using h.root y hy
      · simp [hi]
    have deg := congrArg Polynomial.natDegree eq
    simp at deg
    omega
  apply le_trans _ (Nat.mul_le_mul_left Q count)
  rw [← card_range Q,← card_product]
  apply card_le_card_of_injOn (fun x => (x/p,(x : ZMod p)*c))
  · intro x hx
    exact mem_product.mpr ⟨mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hp.pos).mpr ((h.small _ hx).2.trans_le fit)),
      mem_image_of_mem _ hx⟩
  · intro x hx y hy eq
    have e₁ : x/p = y/p := congrArg Prod.fst eq
    have e₂ : (x : ZMod p)*c = (y : ZMod p)*c := congrArg Prod.snd eq
    have same : x%p = y%p := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (mul_right_cancel₀ hc e₂)
    have eu := Nat.mod_add_div x p
    rw [same,e₁,Nat.mod_add_div] at eu
    exact eu.symm

theorem Light.cube (h : Light p d H B c A) (hp : p.Prime) (hd : 0 < d)
    (hc : c ≠ 0) (fit : H^3 ≤ Q*p) :
    A.card^3 ≤ B^5*(Q*d) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [pow_succ H,sq] at fit
  have h₁ := h.mul h
  have h₂ := h₁.mul h
  have out := h₂.residues hp hd (mul_ne_zero (mul_ne_zero hc hc) hc) fit
  calc
    _ = (A.card*A.card)*A.card := by ring
    _ ≤ (B*B*(A*A).card)*A.card := Nat.mul_le_mul_right _ (h.growth h)
    _ = (B*B)*((A*A).card*A.card) := by ring
    _ ≤ (B*B)*(B*B*B*((A*A)*A).card) := Nat.mul_le_mul_left _ (h₁.growth h)
    _ ≤ (B*B)*(B*B*B*(Q*d)) := by gcongr
    _ = _ := by ring

end BitRace.ShortOrder.Triples

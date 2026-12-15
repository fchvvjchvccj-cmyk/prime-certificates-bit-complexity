import RaceDuoSplit

/-! 对每个足够大的素数单独计数。短周期和全部预筛失败均计入分母。 -/
namespace BitRace.PlusTrace.Duo
open Finset Polynomial

noncomputable def short (K : Type) [Field K] (e : ℕ) : Finset K := by
  classical
  exact (range (2*side e^2)).biUnion fun i => nthRootsFinset (2*(i+1)) (1:K)

theorem short_bound (K : Type) [Field K] (e : ℕ) :
    (short K e).card ≤ 8*(side e^2)^2 := by
  classical
  unfold short
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ range (2*side e^2), 4*side e^2 := by
      apply sum_le_sum
      intro i hi
      apply (root_count _ _).trans
      have := mem_range.mp hi
      omega
    _ = _ := by rw [sum_const,smul_eq_mul,card_range];ring

theorem long_of_not_mem {K : Type} [Field K] {x : K} {e : ℕ}
    (h : x ∉ short K e) : Long x e := by
  classical
  intro d hd ht he
  apply h
  unfold short
  exact mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),
    (mem_nthRootsFinset (by omega : 0<2*(d-1+1)) _).mpr (by rwa [Nat.sub_add_cancel hd])⟩

variable {p : ℕ} [Fact p.Prime]

def win (p : ℕ) [Fact p.Prime] :=
  (univ : Finset (ZMod p)).filter (fun a => check p a.val=true)

def late (p : ℕ) [Fact p.Prime] := (univ : Finset (ZMod p)) \ (win p ∪ blocked p ∪ {0})

theorem late_bound (hp : 2<p) :
    (late p).card ≤ 16*(side (height p.size)^2)^2 := by
  classical
  let e := height p.size
  let S := short (Ext p) e
  let f := fun x : Ext p => x+x⁻¹
  let U := (univ : Finset (ZMod p)) \ (win p ∪ blocked p ∪ {0})
  have hm : Set.MapsTo (embed p) (↑U) (↑(S ∪ S.image f)) := by
    intro a ha
    have hx := (mem_sdiff.mp ha).2
    simp only [mem_union,mem_singleton,not_or] at hx
    have ht : (pair a (p+1)).1 = 2 := by
      by_contra hh
      exact hx.1.2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
    obtain ⟨x,y,hw,hs⟩ := roots (two hp) (embed p a)
    by_cases h₁ : embed p a ∈ S
    · exact mem_union_left _ h₁
    by_cases h₂ : x ∈ S
    · exact mem_union_right _ (mem_image.mpr ⟨x,h₂,(recover hw).trans hs⟩)
    exact (hx.1.1 (mem_filter.mpr ⟨mem_univ _,passes hp a hx.2 hw hs ht
      (long_of_not_mem h₁) (long_of_not_mem h₂)⟩)).elim
  have h₁ := (card_le_card_of_injOn (embed p) hm (embed p).injective.injOn).trans
    (card_union_le _ _)
  have h₂ := card_image_le (f := f) (s := S)
  have h₃ : S.card ≤ 8*(side (height p.size)^2)^2 := short_bound _ _
  change U.card ≤ _
  omega

theorem count (hp : 2<p) :
    p ≤ 2*(win p).card+32*(side (height p.size)^2)^2+1 := by
  have h₃ := late_bound hp
  have h₄ : (late p).card + (win p ∪ blocked p ∪ {0}).card = p := by
    unfold late
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,ZMod.card]
  have h₅ := card_union_le (win p ∪ blocked p) ({0} : Finset (ZMod p))
  rw [card_singleton] at h₅
  have h₆ := card_union_le (win p) (blocked p)
  have h₇ := split_count hp
  omega

omit [Fact p.Prime] in
theorem ratio (hb : 36 ≤ p.size) :
    256*(side (height p.size)^2)^2 ≤ p := by
  rw [show 256=(2:ℕ)^8 by decide,side,← pow_mul,← pow_mul,← pow_add]
  exact Nat.lt_size.mp (by unfold height;omega)

theorem success (hb : 36 ≤ p.size) : 3*p ≤ 8*(win p).card := by
  have hp : 2^35 ≤ p := Nat.lt_size.mp (by omega)
  have := count (by omega : 2<p)
  have := ratio hb
  omega

end BitRace.PlusTrace.Duo

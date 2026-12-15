import RaceStreamDelta

/-! 不要求成功输入构成矩形。每个高段可以有一个任意低段，其余用碰撞对计数。 -/
namespace BitRace.PlusTrace.Turn.Stream
open Finset

structure Chart (p : ℕ) where
  low : Finset (ZMod p)
  high : Finset (ZMod p)
  left : ZMod p → ZMod p
  right : ZMod p → ZMod p
  small : low.card ≤ 2^(p.size/3)
  large : high.card ≤ 2^(p.size-p.size/3)

namespace Chart
variable {p : ℕ} (C : Chart p)

def row (y : ZMod p) := C.low.filter fun a => (a+y)^8=C.left a+C.right y

def values := C.high.biUnion fun y => (C.row y).image fun a => a+y

def collision (a b : ZMod p) :=
  C.high.filter fun y => a≠b ∧ (a+y)^8-(b+y)^8=C.left a-C.left b

theorem cover : C.values ⊆
    (C.high.biUnion fun y => if (C.row y).card≤1 then
      (C.row y).image (fun a => a+y) else ∅) ∪
    ((C.low ×ˢ C.low).biUnion fun ab => (C.collision ab.1 ab.2).image fun y => ab.1+y) := by
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_biUnion.mp hx
  by_cases h : (C.row y).card≤1
  · exact mem_union_left _ (mem_biUnion.mpr ⟨y,hy,by rw [ite_eq_left h];exact he⟩)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨b,hb,hne⟩ := exists_mem_ne (lt_of_not_ge h) a
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  refine mem_union_right _ (mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,
    mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hne.symm,?_⟩,rfl⟩⟩)
  change (a+y)^8-(b+y)^8=C.left a-C.left b
  rw [ea,eb,add_sub_add_right_eq_sub]

theorem bound [Fact p.Prime] (hp : 8<p) :
    C.values.card ≤ 8*2^(p.size-p.size/3) := by
  apply (card_le_card C.cover).trans
  apply (card_union_le _ _).trans
  have hm : C.low.card*C.low.card ≤ 2^(p.size-p.size/3) := by
    apply (Nat.mul_le_mul C.small C.small).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply le_trans (b:=C.high.card*1+(C.low ×ˢ C.low).card*7)
  · apply Nat.add_le_add
    · apply Turn.union
      intro y _
      split
      next h => exact card_image_le.trans h
      · simp
    · apply Turn.union
      rintro ⟨a,b⟩ _
      apply card_image_le.trans
      by_cases h : a=b
      · simp [collision,h]
      exact difference hp h _ _ fun _ hy => (mem_filter.mp hy).2.2
  rw [card_product]
  have := C.large
  omega

end Chart
end BitRace.PlusTrace.Turn.Stream

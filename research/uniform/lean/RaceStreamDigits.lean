import RaceStreamMass

/-! 将同一份通信记录固定后，两边的局部计算可任意复杂。
    允许非确定选取记录，允许在余数域中用相加读出两半输出。 -/
namespace BitRace.PlusTrace.Turn.Stream
open Finset
variable {p s q : ℕ} [Fact p.Prime]

def radix (p : ℕ) := 2^(p.size/3)
def lo (x : ZMod p) : ZMod p := ↑(x.val % radix p)
def hi (x : ZMod p) : ZMod p := ↑(radix p * (x.val / radix p))

theorem join (x : ZMod p) : lo x + hi x=x := by
  rw [lo,hi,←Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

abbrev Log (s q : ℕ) := Fin q → Fin (2^s)

structure Decoder (p s q : ℕ) where
  left : ℕ → Log s q → ZMod p → ZMod p
  right : ℕ → Log s q → ZMod p → ZMod p

namespace Decoder
variable (D : Decoder p s q)

def chart (i : ℕ) (t : Log s q) : Chart p where
  low := (range (radix p)).image (fun n : ℕ => (n:ZMod p))
  high := (range (2^(p.size-p.size/3))).image (fun n => ((radix p*n:ℕ):ZMod p))
  left := D.left i t
  right := D.right i t
  small := card_image_le.trans (card_range _).le
  large := card_image_le.trans (card_range _).le

noncomputable def library (budget : s*q≤p.size/12) : Library p := by
  classical
  refine ⟨fun i => univ.image (D.chart i),fun i => card_image_le.trans ?_⟩
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) budget

theorem represented (i : ℕ) (t : Log s q) (x : ZMod p)
    (h : x^8=D.left i t (lo x)+D.right i t (hi x)) :
    x ∈ (D.chart i t).values := by
  have hl : lo x ∈ (D.chart i t).low :=
    mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt x.val (show 0<radix p by unfold radix;positivity)),rfl⟩
  have hu : x.val / radix p < 2^(p.size-p.size/3) := by
    apply (Nat.div_lt_iff_lt_mul (by unfold radix;positivity)).mpr
    rw [radix,←pow_add,Nat.sub_add_cancel (by omega)]
    exact x.val_lt.trans (Nat.lt_size_self p)
  have hh : hi x ∈ (D.chart i t).high := mem_image.mpr ⟨_,mem_range.mpr hu,rfl⟩
  exact mem_biUnion.mpr ⟨_,hh,mem_image.mpr ⟨_,mem_filter.mpr ⟨hl,by rw [join];exact h⟩,join x⟩⟩

theorem exposed (budget : s*q≤p.size/12) (i : ℕ) (t : Log s q) (x : ZMod p)
    (h : x^8=D.left i t (lo x)+D.right i t (hi x)) :
    x ∈ ((D.library budget).pages i).biUnion Chart.values := by
  classical
  exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨t,mem_univ _,rfl⟩,D.represented i t x h⟩

end Decoder
end BitRace.PlusTrace.Turn.Stream

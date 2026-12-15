import RaceStepStack

/-! 两栈读出各自固定长度的低位在前字，允许不同权重、空字和冗余代表元。 -/
namespace BitRace.PlusTrace.Step
open Finset Duo
variable {p : ℕ}

structure Layout (p : ℕ) where
  left : ℕ
  right : ℕ
  u : ZMod p
  v : ZMod p

def Layout.value (l : Layout p) (s : Pair) : ZMod p :=
  l.u * (read (s.1.take l.left) : ZMod p) + l.v * (read (s.2.take l.right) : ZMod p)

def small (p m : ℕ) : Finset (ZMod p) :=
  (range (2^m)).image (fun i : ℕ => (i:ZMod p)) ∪ (range (2^m)).image (fun i : ℕ => -(i:ZMod p))

def deltas (l : Layout p) (m : ℕ) :=
  (range (m+1)).biUnion fun i =>
    (small p i ×ˢ small p (m-i)).image fun ab => l.u*ab.1+l.v*ab.2

theorem small_card (p i : ℕ) : (small p i).card ≤ 2*2^i := by
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (card_range _).le)
    (card_image_le.trans (card_range _).le)

theorem capacity (l : Layout p) (m : ℕ) : (deltas l m).card ≤ (m+1)*(4*2^m) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ range (m+1), 4*2^m := by
      apply sum_le_sum
      intro i hi
      have he : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
      apply card_image_le.trans
      rw [card_product]
      apply (Nat.mul_le_mul (small_card _ _) (small_card _ _)).trans
      rw [mul_mul_mul_comm,←pow_add,Nat.add_sub_of_le he]
      exact le_rfl
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem cat (a x : Bits) : read (a++x) = read a + 2^a.length*read x := by
  induction a with
  | nil => simp [Duo.read]
  | cons e a ih =>
    simp only [List.cons_append,List.length_cons,Duo.read,ih,pow_succ]
    ring

theorem difference (a c x : Bits) (h : a.length=c.length) (w m : ℕ) (hl : a.length ≤ m) :
    (read ((c++x).take w):ZMod p) - read ((a++x).take w) ∈ small p m := by
  let u := read (c.take w)
  let v := read (a.take w)
  have hu : u < 2^m := (Duo.bound _).trans_le (Nat.pow_le_pow_right (by decide)
    (by rw [List.length_take];omega))
  have hv : v < 2^m := (Duo.bound _).trans_le (Nat.pow_le_pow_right (by decide)
    (by rw [List.length_take];omega))
  rw [List.take_append,List.take_append,cat,cat,List.length_take,List.length_take,h]
  simp only [Nat.cast_add,add_sub_add_right_eq_sub]
  change (u:ZMod p)-v ∈ small p m
  rcases le_total v u with h|h
  · exact mem_union_left _ (mem_image.mpr ⟨u-v,mem_range.mpr (by omega),Nat.cast_sub h⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨v-u,mem_range.mpr (by omega),by
      rw [Nat.cast_sub h,neg_sub]⟩)

theorem limited (l : Layout p) {s r : Pair} {t m : ℕ} (hc : Common s r t)
    (ha : s.1.length=r.1.length) (hb : s.2.length=r.2.length) (ht : t≤2*m) :
    l.value r-l.value s ∈ deltas l m := by
  obtain ⟨a,b,c,d,x,y,rfl,rfl,h⟩ := hc
  simp only [List.length_append,Nat.add_right_cancel_iff] at ha hb
  apply mem_biUnion.mpr
  refine ⟨a.length,mem_range.mpr (by omega),?_⟩
  refine mem_image.mpr ⟨((read ((c++x).take l.left):ZMod p) - read ((a++x).take l.left),
    (read ((d++y).take l.right):ZMod p) - read ((b++y).take l.right)),mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact difference a c x ha l.left _ le_rfl
  · exact difference b d y hb l.right (m-a.length) (by omega)
  simp only [Layout.value]
  ring

end BitRace.PlusTrace.Step

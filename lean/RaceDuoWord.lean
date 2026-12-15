import RaceDuoCounts

/-! 低位在先的定长选择字。无效范围、早拒和晚拒都占真实叶。 -/
namespace BitRace.PlusTrace.Duo
open Finset Replay

def read : Bits → ℕ
  | [] => 0
  | d::z => d.toNat+2*read z

theorem bound (z : Bits) : read z < 2^z.length := by
  induction z with
  | nil => decide
  | cons d z ih => cases d <;> simp only [read,Bool.toNat_false,Bool.toNat_true,
      List.length_cons,pow_succ] <;> omega

theorem unique {x y : Bits} (hl : x.length=y.length) (he : read x=read y) : x=y := by
  induction x generalizing y with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons d x ih =>
    cases y with
    | nil => simp at hl
    | cons c y =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      cases d <;> cases c <;> simp only [read,Bool.toNat_false,Bool.toNat_true] at he
      · rw [ih hl (by omega)]
      · omega
      · omega
      · rw [ih hl (by omega)]

theorem encode {a b : ℕ} (ha : a < 2^b) : ∃ z : Bits, z.length=b ∧ read z=a := by
  induction b generalizing a with
  | zero => exact ⟨[],rfl,by simp [read];omega⟩
  | succ b ih =>
    rw [pow_succ] at ha
    obtain ⟨z,hl,he⟩ := ih (a := a/2) (by omega)
    refine ⟨decide (a%2=1)::z,by simp [hl],?_⟩
    by_cases h : a%2=1 <;> simp [read,h,he] <;> omega

structure Uniform (n : ℕ) (t : Tree) : Prop where
  len : ∀ z, z ∈ t.leaves ↔ z.length=width n
  yes : ∀ z ∈ t.leaves, t.accept z=choose n (read z)

def deep (n : ℕ) (t : Tree) := t.leaves.filter fun z => openWord n (read z)=true

namespace Uniform
variable {p : ℕ} {t : Tree} (h : Uniform p t)
include h

theorem card : t.leaves.card=2^width p := by
  have hs : t.leaves.image read=range (2^width p) := by
    ext a
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [← (h.len _).mp hz];exact bound z
    · intro ha
      obtain ⟨z,hz,he⟩ := encode ha
      exact ⟨z,(h.len _).mpr hz,he⟩
  have hi : Set.InjOn read (↑t.leaves) :=
    fun _ hx _ hy he => unique (((h.len _).mp hx).trans ((h.len _).mp hy).symm) he
  rw [← card_image_of_injOn hi,hs,card_range]

theorem accepts (z : Bits) :
    t.accept z=true ↔ z.length=width p ∧ choose p (read z)=true := by
  constructor
  · intro hz
    have hl := Tree.accepted_leaf hz
    exact ⟨(h.len _).mp hl,(h.yes _ hl).symm.trans hz⟩
  · rintro ⟨hl,hz⟩
    exact (h.yes _ ((h.len _).mpr hl)).trans hz

variable [Fact p.Prime]

theorem good (hb : 36 ≤ p.size) : (win p).card ≤ t.good.card := by
  have hw : width p=p.size := by unfold width;omega
  rw [← card_image_of_injective (win p) (ZMod.val_injective _)]
  apply card_le_card_of_surjOn read
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨z,hz,he⟩ := encode ((ZMod.val_lt a).trans (Nat.lt_size_self _))
  have hl := (h.len z).mpr (hz.trans hw.symm)
  refine ⟨z,mem_filter.mpr ⟨hl,?_⟩,he⟩
  rw [h.yes _ hl,he,choose,ite_eq_right (by omega : ¬ p.size<36),attempt_eq]
  exact (mem_filter.mp ha).2

theorem back (hb : 36 ≤ p.size) : (deep p t).card ≤ (win p).card+(late p).card := by
  have hp : 2^35 ≤ p := Nat.lt_size.mp (by omega)
  have hm : Set.MapsTo read (↑(deep p t)) (↑((win p ∪ late p).image ZMod.val)) := by
    intro z hz
    have ho := (mem_filter.mp hz).2
    have hv : read z < p := by
      simp only [openWord,dite_eq_left (Fact.out : p.Prime).pos,decide_eq_true_eq] at ho
      exact ho.2.1
    let a := (read z : ZMod p)
    have he : a.val=read z := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hv]
    refine mem_image.mpr ⟨a,?_,he⟩
    rw [← he] at ho
    obtain ⟨ha,ht⟩ := (gate (by omega : 2<p) a).mp ho
    by_cases hs : a ∈ win p
    · exact mem_union_left _ hs
    · apply mem_union_right
      simp [late,blocked,hs,ha,ht]
  have hi : Set.InjOn read (↑(deep p t)) := fun _ hx _ hy he =>
    unique (((h.len _).mp (mem_filter.mp hx).1).trans ((h.len _).mp (mem_filter.mp hy).1).symm) he
  exact (card_le_card_of_injOn _ hm hi).trans (card_image_le.trans (card_union_le _ _))

end Uniform
end BitRace.PlusTrace.Duo

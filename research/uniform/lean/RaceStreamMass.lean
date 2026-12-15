import RaceStreamSplit

/-! 对前三分之一位长的低段和剩下的高段分别计数。仅对成功字施加条件。 -/
namespace BitRace.PlusTrace.Turn.Stream
open Step Replay Finset

def blocks (b : ℕ) := b/18
def input (p i : ℕ) (z : Bits) := base p z ^ top (p-1) (3*i)

structure Library (p : ℕ) where
  pages : ℕ → Finset (Chart p)
  cap : ∀ i, (pages i).card ≤ 2^(p.size/12)

variable {p : ℕ} (L : Library p) (t : Tree)

def cheap (i : ℕ) := t.good.filter fun z => input p i z ∈ (L.pages i).biUnion Chart.values

def rare := (range (blocks p.size)).biUnion (cheap L t)

variable [Fact p.Prime] (hb : 65536≤p.size) (hw : Fold.pick p=p.size-1)
  (spec : Fold.Uniform p t)
include hb hw spec

theorem short {i : ℕ} (hi : i<blocks p.size) :
    (cheap L t i).card ≤ 8*2^(p.size/12+(p.size-p.size/3)+p.size/6) := by
  have hp : 8<p := by have := Nat.lt_size.mp (show 4<p.size by omega);omega
  have he := top_pos (show 0<p-1 by omega) (3*i)
  have hd : top (p-1) (3*i) ≤ 2^(p.size/6) :=
    (top_bound _ _).le.trans (Nat.pow_le_pow_right (by decide) (by unfold blocks at hi;omega))
  let D := (L.pages i).biUnion Chart.values
  have hm : D.card ≤ 2^(p.size/12)*(8*2^(p.size-p.size/3)) :=
    (Turn.union fun C _ => Chart.bound C hp).trans (Nat.mul_le_mul_right _ (L.cap i))
  have hs : cheap L t i ⊆ t.leaves := (filter_subset _ _).trans (filter_subset _ _)
  have ht : (cheap L t i).card ≤ (D.image (fun x => x-1)).card*top (p-1) (3*i) := by
    apply Turn.count (base p) he (u:=1) (v:=1) one_ne_zero one_ne_zero _ _
      ((distinct spec hw (by omega)).mono hs)
    intro z hz
    simp only [pow_zero,one_mul]
    exact mem_image.mpr ⟨_,(mem_filter.mp hz).2,rfl⟩
  apply ht.trans
  apply (Nat.mul_le_mul (card_image_le.trans hm) hd).trans
  rw [pow_add,pow_add]
  exact le_of_eq (by ring)

theorem density : 64*(rare L t).card ≤ t.leaves.card := by
  have hm := Turn.union (s:=range (blocks p.size)) (f:=cheap L t)
    (fun _ hi => short L t hb hw spec (mem_range.mp hi))
  apply (Nat.mul_le_mul_left _ hm).trans
  rw [spec.card,hw,card_range]
  have hl : blocks p.size≤2^p.size.size :=
    (Nat.div_le_self _ 18).trans (Nat.lt_size_self _).le
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)).trans
  rw [show (64:ℕ)=2^6 by decide,show (8:ℕ)=2^3 by decide,←pow_add,←pow_add,←pow_add]
  have := Solo.log_control (by omega : 192≤p.size/2)
  have hl' : p.size.size≤(p.size/2).size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Nat.lt_size_self (p.size/2)
    omega
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem majority : 31*t.good.card ≤ 32*(t.good \ rare L t).card := by
  have hr := density L t hb hw spec
  have h := spec.losses (by omega)
  have hm : 1≤Solo.scale p-1 := by unfold Solo.scale;omega
  have hh := (Nat.le_mul_of_pos_left _ hm).trans h
  have he := card_sdiff_add_card_eq_card (show t.good ⊆ t.leaves from filter_subset _ _)
  have hi := le_card_sdiff (t:=t.good) (s:=rare L t)
  omega

end BitRace.PlusTrace.Turn.Stream

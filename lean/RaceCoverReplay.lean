import RaceCoverSeedRate

/-! 重放端在零或越界字上省去因子查找。后端计入分解搜索和全部核验。 -/
namespace BitRace.PlusTrace.Cover
open Finset Replay
open Duo (read width bound encode unique)

structure Matches (judge : ℕ → ℕ → Bool) (n : ℕ) (t : Tree) : Prop where
  len : ∀ z, z ∈ t.leaves ↔ z.length=width n
  yes : ∀ z ∈ t.leaves, t.accept z=judge n (read z)

abbrev Uniform := Matches choose

def deep (n : ℕ) (t : Tree) := t.leaves.filter fun z => 0<read z ∧ read z<n

namespace Matches
variable {judge : ℕ → ℕ → Bool}
variable {p : ℕ} {t : Tree} (h : Matches judge p t)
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
    t.accept z=true ↔ z.length=width p ∧ judge p (read z)=true := by
  constructor
  · intro hz
    have hl := Tree.accepted_leaf hz
    exact ⟨(h.len _).mp hl,(h.yes _ hl).symm.trans hz⟩
  · rintro ⟨hl,hz⟩
    exact (h.yes _ ((h.len _).mpr hl)).trans hz

variable [Fact p.Prime]

theorem good {r : ℕ} {l : List ℕ} (hb : 36 ≤ p.size)
    (eq : ∀ a, judge p a=check p r l a) : (winners p r l).card ≤ t.good.card := by
  have hw : width p=p.size := by unfold width;omega
  rw [← card_image_of_injective (winners p r l) (ZMod.val_injective _)]
  apply card_le_card_of_surjOn read
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨z,hz,he⟩ := encode ((ZMod.val_lt a).trans (Nat.lt_size_self _))
  have hl := (h.len z).mpr (hz.trans hw.symm)
  refine ⟨z,mem_filter.mpr ⟨hl,?_⟩,he⟩
  rw [h.yes _ hl,he,eq]
  exact (mem_filter.mp ha).2


omit [Fact p.Prime] in
theorem back : (deep p t).card ≤ p := by
  have hm : Set.MapsTo read (↑(deep p t)) (↑(range p)) :=
    fun _ hz => mem_range.mpr (mem_filter.mp hz).2.2
  have hi : Set.InjOn read (↑(deep p t)) := fun _ hx _ hy he =>
    unique (((h.len _).mp (mem_filter.mp hx).1).trans ((h.len _).mp (mem_filter.mp hy).1).symm) he
  exact (card_le_card_of_injOn _ hm hi).trans (card_range p).le

end Matches
namespace Matches
variable {judge : ℕ → ℕ → Bool}
variable {p F W : ℕ} {t : Tree} (h : Matches judge p t)
include h

omit h in
theorem paid (hcost : ∀ z ∈ t.leaves, t.cost z ≤ F+
    if 0<read z ∧ read z<p then W else 0) :
    (∑ z ∈ t.leaves, t.cost z) ≤ t.leaves.card*F+(deep p t).card*W := by
  refine (sum_le_sum hcost).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  exact le_rfl

theorem cancel (b : ℕ) :
    t.Pays b ↔ (∑ z ∈ t.leaves, t.cost z) < CM.U b * t.good.card := by
  let w : ℚ := 1/2^width p
  have hw : 0<w := by unfold w;positivity
  have hz (z : Bits) (hl : z ∈ t.leaves) : weight z=w := by rw [weight,(h.len _).mp hl]
  have hg : t.mass=t.good.card*w := by
    unfold Tree.mass
    calc
      _ = ∑ _ ∈ t.good, w := sum_congr rfl fun z h => hz z (mem_filter.mp h).1
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hc : (∑ z ∈ t.leaves, weight z * (t.cost z : ℚ)) =
      w * ((∑ z ∈ t.leaves, t.cost z : ℕ) : ℚ) := by
    rw [Nat.cast_sum,mul_sum]
    exact sum_congr rfl fun z hl => by rw [hz z hl]
  rw [Tree.Pays,hg,hc,← mul_assoc,mul_comm _ w,mul_lt_mul_iff_right₀ hw]
  norm_cast

variable [Fact p.Prime]

theorem profit (hb : 36 ≤ p.size)
    (sel : ∃ r l, Part p r l ∧ Enough p r l ∧ ∀ a, judge p a=check p r l a)
    (hcost : ∀ z ∈ t.leaves, t.cost z ≤ F+if 0<read z ∧ read z<p then W else 0)
    (limit : 16*p.size*F + 8*p.size*W < (8*p.size-1)*CM.U p.size) :
    t.Pays p.size := by
  have hw : width p=p.size := by unfold width;omega
  obtain ⟨r,l,hr,he,eq⟩ := sel
  have hg := h.good hb eq
  have hl := rate hb hr he
  have hs : (8*p.size-1)*p ≤ 8*p.size*t.good.card := hl.trans (Nat.mul_le_mul_left _ hg)
  have ht : (8*p.size-1)*t.leaves.card ≤ 16*p.size*t.good.card := by
    rw [h.card,hw]
    have hm : 2^(p.size-1) ≤ p := Nat.lt_size.mp (by omega)
    have hx : 2^p.size=2^(p.size-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    rw [hx]
    have hh := Nat.mul_le_mul_left (8*p.size-1) hm
    nlinarith only [hh,hs]
  have hd : (8*p.size-1)*(deep p t).card ≤ 8*p.size*t.good.card :=
    (Nat.mul_le_mul_left _ h.back).trans hs
  have hp : 0<t.good.card :=
    Nat.pos_of_mul_pos_left ((Nat.mul_pos (by omega : 0<8*p.size-1)
      (Fact.out : p.Prime).pos).trans_le hs)
  have hi := Nat.mul_lt_mul_of_pos_right limit hp
  have hf := Nat.mul_le_mul_right F ht
  have hj := Nat.mul_le_mul_right W hd
  apply (h.cancel _).mpr
  apply lt_of_le_of_lt (paid hcost)
  apply Nat.lt_of_mul_lt_mul_left (a := 8*p.size-1)
  nlinarith only [hi,hf,hj]

end Matches

theorem frozen {S : Type} [Fintype S] (P : Plan S)
    (judge : ℕ → ℕ → Bool)
    (spec : ∀ n, Matches judge n (P.tree n))
    (ok : ∀ {n a}, judge n a=true → Nat.Prime n)
    (existsWord : ∀ {p : ℕ}, p.Prime → ∃ a<2^width p, judge p a=true)
    (sel : ∀ p : ℕ, p.Prime → 36 ≤ p.size →
      ∃ r l, Part p r l ∧ Enough p r l ∧ ∀ a, judge p a=check p r l a)
    (F W : ℕ → ℕ) (m : ℕ) (hm : 36 ≤ m)
    (verify : ∀ n : ℕ, m ≤ n.size → ∀ z ∈ (P.tree n).leaves,
      (P.tree n).time z + 1 < CM.V n.size)
    (cost : ∀ p : ℕ, p.Prime → m ≤ p.size → ∀ z ∈ (P.tree p).leaves,
      (P.tree p).cost z ≤ F p+if 0<read z ∧ read z<p then W p else 0)
    (limit : ∀ p : ℕ, p.Prime → m ≤ p.size →
      16*p.size*F p + 8*p.size*W p < (8*p.size-1)*CM.U p.size) : D3.Frozen := by
  apply frozen_of_replay P _ (E := m) (F := m)
  · intro b hb n hn
    subst b;exact verify n hb
  · intro b hb p hp hs
    subst b
    let : Fact p.Prime := ⟨hp⟩
    exact (spec p).profit (hm.trans hb) (sel p hp (hm.trans hb)) (cost p hp hb) (limit p hp hb)
  · constructor
    · intro p hp
      obtain ⟨a,ha,he⟩ := existsWord hp
      obtain ⟨z,hz,hr⟩ := encode ha
      exact ⟨z,((spec p).accepts z).mpr ⟨hz,by rw [hr,he]⟩⟩
    · intro n z h
      obtain ⟨hl,he⟩ := ((spec n).accepts z).mp h
      exact ⟨ok he,by unfold width at hl;omega,by unfold width at hl;unfold budget;nlinarith [show z.length≤n.size+1 by omega]⟩

end BitRace.PlusTrace.Cover

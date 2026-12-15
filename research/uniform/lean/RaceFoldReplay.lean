import RaceFoldPick

/-! 新长度的重放条件。所有叶都受验证时限约束，失败叶也要支付制证费用。 -/
namespace BitRace.PlusTrace.Fold
open Finset Replay
open Solo (accept scale safe)
open Duo (read encode bound unique)

structure Uniform (n : ℕ) (t : Tree) : Prop where
  len : ∀ z, z ∈ t.leaves ↔ z.length=pick n
  yes : ∀ z ∈ t.leaves, t.accept z=accept n (read z+1)

namespace Uniform
variable {p : ℕ} {t : Tree} (h : Uniform p t)
include h

theorem card : t.leaves.card=2^pick p := by
  have hs : t.leaves.image read=range (2^pick p) := by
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
    t.accept z=true ↔ z.length=pick p ∧ accept p (read z+1)=true := by
  constructor
  · intro hz
    have hl := Tree.accepted_leaf hz
    exact ⟨(h.len _).mp hl,(h.yes _ hl).symm.trans hz⟩
  · rintro ⟨hl,hz⟩
    exact (h.yes _ ((h.len _).mpr hl)).trans hz


theorem reach (hp : p.Prime) : ∃ z ∈ t.good, z.length=pick p := by
  obtain ⟨a,ha,he⟩ := found hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  obtain ⟨z,hz,hr⟩ := encode (by omega : a-1<2^pick p)
  exact ⟨z,mem_filter.mpr ⟨(h.len _).mpr hz,(h.accepts _).mpr ⟨hz,by
    rwa [hr,Nat.sub_add_cancel hl]⟩⟩,hz⟩

theorem cancel (b : ℕ) :
    t.Pays b ↔ (∑ z ∈ t.leaves, t.cost z) < CM.U b * t.good.card := by
  let w : ℚ := 1/2^pick p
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


theorem losses (hb : 36≤p.size) :
    (scale p-1)*(t.leaves \ t.good).card ≤ t.good.card := by
  have hm : Set.MapsTo (fun z => read z+1) (↑(t.leaves \ t.good)) (↑(missed p)) := by
    intro z hz
    obtain ⟨hl,hh⟩ := mem_sdiff.mp hz
    have hv := bound z
    rw [(h.len _).mp hl] at hv
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _,hv⟩,?_⟩
    rw [← h.yes _ hl]
    exact Bool.eq_false_iff.mpr (fun he => hh (mem_filter.mpr ⟨hl,he⟩))
  have hi : Set.InjOn (fun z => read z+1) (↑(t.leaves \ t.good)) :=
    fun _ hx _ hy he => unique (((h.len _).mp (mem_sdiff.mp hx).1).trans
      ((h.len _).mp (mem_sdiff.mp hy).1).symm) (Nat.add_right_cancel he)
  have ht := (Nat.mul_le_mul_left _ (card_le_card_of_injOn _ hm hi)).trans (misses hb)
  have he := card_sdiff_add_card_eq_card (show t.good ⊆ t.leaves from filter_subset _ _)
  rw [h.card] at he
  rw [Nat.sub_mul,one_mul];omega

theorem profit {C W : ℕ} (hb : 36≤p.size)
    (good : ∀ z ∈ t.good, t.cost z ≤ C)
    (failed : ∀ z ∈ t.leaves \ t.good, t.cost z ≤ W)
    (limit : (scale p-1)*C+W < (scale p-1)*CM.U p.size) : t.Pays p.size := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨z,hz,_⟩ := h.reach hp
  have hh := Nat.mul_lt_mul_of_pos_right limit (card_pos.mpr ⟨z,hz⟩)
  have hf := Nat.mul_le_mul_right W (h.losses hb)
  have he := Nat.add_le_add (sum_le_sum failed) (sum_le_sum good)
  rw [sum_sdiff (show t.good ⊆ t.leaves from filter_subset _ _),sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at he
  apply (h.cancel _).mpr
  apply he.trans_lt
  apply Nat.lt_of_mul_lt_mul_left (a:=scale p-1)
  nlinarith only [hh,hf]

end Uniform

theorem frozen {S : Type} [Fintype S] (P : Plan S)
    (spec : ∀ n, Uniform n (P.tree n))
    (C W : ℕ → ℕ) (m : ℕ) (hm : 36 ≤ m)
    (verify : ∀ n : ℕ, m ≤ n.size → ∀ z ∈ (P.tree n).leaves,
      (P.tree n).time z + 1 < CM.V n.size)
    (good : ∀ p : ℕ, p.Prime → m ≤ p.size → ∀ z ∈ (P.tree p).good,
      (P.tree p).cost z ≤ C p)
    (failed : ∀ p : ℕ, p.Prime → m ≤ p.size → ∀ z ∈ (P.tree p).leaves \ (P.tree p).good,
      (P.tree p).cost z ≤ W p)
    (limit : ∀ p : ℕ, p.Prime → m ≤ p.size →
      (scale p-1)*C p+W p < (scale p-1)*CM.U p.size) : D3.Frozen := by
  apply frozen_of_replay P _ (E:=m) (F:=m)
  · intro b hb n hn
    subst b;exact verify n hb
  · intro b hb p hp hs
    subst b
    let : Fact p.Prime := ⟨hp⟩
    exact (spec p).profit (hm.trans hb) (good p hp hb) (failed p hp hb) (limit p hp hb)
  · constructor
    · intro p hp
      obtain ⟨z,hz,_⟩ := (spec p).reach hp
      exact ⟨z,(mem_filter.mp hz).2⟩
    · intro n z h
      obtain ⟨hl,he⟩ := ((spec n).accepts z).mp h
      have hpos := (bounds n).1
      have := (bounds n).2.trans (Solo.length_bound n).2
      exact ⟨safe he,by omega,by unfold budget;nlinarith [show z.length≤n.size+1 by omega]⟩

end BitRace.PlusTrace.Fold

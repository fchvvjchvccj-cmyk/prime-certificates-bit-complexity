import RaceSoloLog

/-! 只读入选定的位数。将字值加一作为底数，按成功和失败分别计入重放成本。 -/
namespace BitRace.PlusTrace.Solo
open Finset Replay
open Duo (read encode bound unique)

def length (n : ℕ) := match select n with
  | some c => best n c
  | none => max 1 (n.size-1)

theorem length_bound (n : ℕ) : 0<length n ∧ length n ≤ max 1 (n.size-1) := by
  unfold length
  split
  next c he =>
    obtain ⟨hb,h,hs⟩ := selected he
    exact ⟨best_pos h hb,((best_le _ _).trans (width_le h hs)).trans (le_max_right _ _)⟩
  · exact ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),le_rfl⟩

def miss (p : ℕ) := (Icc 1 (2^length p)).filter fun a => accept p a=false

theorem miss_bound {p : ℕ} [Fact p.Prime] (hb : 36≤p.size) :
    scale p*(miss p).card ≤ 2^length p := by
  unfold miss length accept
  cases he : select p with
  | none => simpa only [max_eq_right (by omega : 1≤p.size-1)] using back hb
  | some c =>
    obtain ⟨_,h,hs⟩ := selected he
    exact best_rate h hb hs

theorem existsWord {p : ℕ} (hp : p.Prime) :
    ∃ a ∈ Icc 1 (2^length p), accept p a=true := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hb : p.size<36
  · refine ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.one_le_pow _ _ (by decide)⟩,?_⟩
    simp [accept,select,hb,Cover.auto,Cover.run,EuclidStrip.correct,hp]
  by_contra! hh
  have he : miss p=Icc 1 (2^length p) :=
    filter_eq_self.mpr (by intro a ha;simpa using hh a ha)
  have ht := miss_bound (by omega : 36≤p.size)
  rw [he,Nat.card_Icc,Nat.add_sub_cancel] at ht
  have hs : 1<scale p := by unfold scale;omega
  exact (Nat.lt_irrefl _) ((Nat.mul_lt_mul_of_pos_right hs (by positivity : 0<2^length p)).trans_le
    (ht.trans (by simp)))

structure Uniform (n : ℕ) (t : Tree) : Prop where
  len : ∀ z, z ∈ t.leaves ↔ z.length=length n
  yes : ∀ z ∈ t.leaves, t.accept z=accept n (read z+1)

namespace Uniform
variable {p : ℕ} {t : Tree} (h : Uniform p t)
include h

theorem card : t.leaves.card=2^length p := by
  have hs : t.leaves.image read=range (2^length p) := by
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
    t.accept z=true ↔ z.length=length p ∧ accept p (read z+1)=true := by
  constructor
  · intro hz
    have hl := Tree.accepted_leaf hz
    exact ⟨(h.len _).mp hl,(h.yes _ hl).symm.trans hz⟩
  · rintro ⟨hl,hz⟩
    exact (h.yes _ ((h.len _).mpr hl)).trans hz


theorem reach (hp : p.Prime) : ∃ z ∈ t.good, z.length=length p := by
  obtain ⟨a,ha,he⟩ := existsWord hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  obtain ⟨z,hz,hr⟩ := encode (by omega : a-1<2^length p)
  exact ⟨z,mem_filter.mpr ⟨(h.len _).mpr hz,(h.accepts _).mpr ⟨hz,by
    rwa [hr,Nat.sub_add_cancel hl]⟩⟩,hz⟩

theorem cancel (b : ℕ) :
    t.Pays b ↔ (∑ z ∈ t.leaves, t.cost z) < CM.U b * t.good.card := by
  let w : ℚ := 1/2^length p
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
  have hm : Set.MapsTo (fun z => read z+1) (↑(t.leaves \ t.good)) (↑(miss p)) := by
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
  have ht := (Nat.mul_le_mul_left _ (card_le_card_of_injOn _ hm hi)).trans (miss_bound hb)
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
      have := length_bound n
      exact ⟨safe he,by omega,by unfold budget;nlinarith [show z.length≤n.size+1 by omega]⟩

end BitRace.PlusTrace.Solo

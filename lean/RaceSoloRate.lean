import RaceSoloSelect

/-! 第九轮的失败集也可以限制到前半段正整数。所有分支都没有零字或越界字损失。 -/
namespace BitRace.PlusTrace.Solo
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem lower (hb : 36≤p.size) : 2^(p.size-1)<p := by
  have hp := (Fact.out : p.Prime)
  have hle : 2^(p.size-1)≤p := Nat.lt_size.mp (by omega)
  by_contra! hh
  have he := le_antisymm hle hh
  have hx : 2 ∣ p := he ▸ dvd_pow_self 2 (by omega : p.size-1≠0)
  have := (hp.dvd_iff_eq (by decide : 2≠1)).mp hx
  have := Nat.lt_size.mp (by omega : 35<p.size)
  omega

theorem back (hb : 36≤p.size) :
    scale p*((Icc 1 (2^(p.size-1))).filter fun a => Cover.auto p a=false).card ≤
      2^(p.size-1) := by
  obtain ⟨r,l,h,he,eq⟩ := Cover.selection p Fact.out hb
  let S := (Icc 1 (2^(p.size-1))).filter fun a => Cover.auto p a=false
  let G := Cover.winners p r l
  have hl := lower hb
  have hm : Set.MapsTo (fun a : ℕ => (a:ZMod p)) (↑S)
      (↑((univ : Finset (ZMod p)) \ (G ∪ {0}))) := by
    intro a ha
    obtain ⟨hx,hy⟩ := mem_filter.mp ha
    obtain ⟨ha,hx⟩ := mem_Icc.mp hx
    have hu := hx.trans_lt hl
    have hv : (a:ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt ha hu
    rw [eq] at hy
    simp [G,Cover.winners,ZMod.val_natCast,Nat.mod_eq_of_lt hu,hv,hy]
  have hi : Set.InjOn (fun a : ℕ => (a:ZMod p)) (↑S) := by
    intro a ha b ht hx
    have h₁ := (mem_Icc.mp (mem_filter.mp ha).1).2.trans_lt hl
    have h₂ := (mem_Icc.mp (mem_filter.mp ht).1).2.trans_lt hl
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] using congrArg ZMod.val hx
  have hz : (0:ZMod p) ∉ G := by
    simp [G,Cover.winners,Cover.spec (Fact.out : p.Prime).pos]
  have hc := card_le_card_of_injOn _ hm hi
  rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,union_comm,
    singleton_union,card_insert_of_notMem hz] at hc
  have hg : p≤G.card+Cover.volume p r l+1 := Cover.count h
  have ht : S.card≤Cover.volume p r l := by omega
  have hp := Nat.lt_size_self p
  rw [show 2^p.size=2^(p.size-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at hp
  apply (Nat.mul_le_mul_left (scale p) ht).trans
  unfold Cover.Enough at he
  unfold scale
  rw [show 16*p.size=2*(8*p.size) by ring,mul_assoc] at he
  omega

def losses (n : ℕ) := (Icc 1 (2^span n)).filter fun a => accept n a=false

theorem rate (hb : 36≤p.size) : scale p*(losses p).card ≤ 2^span p := by
  unfold losses accept span
  cases he : select p with
  | none =>
    simpa only [max_eq_right (by omega : 1≤p.size-1)] using back hb
  | some c =>
    obtain ⟨_,h,hs⟩ := selected he
    exact single h hs hb

theorem complete (p : ℕ) (hp : p.Prime) :
    ∃ a ∈ Icc 1 (2^span p), accept p a=true := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hb : p.size<36
  · refine ⟨1,mem_Icc.mpr ⟨le_rfl,by exact Nat.one_le_pow _ _ (by decide)⟩,?_⟩
    simp [accept,select,hb,Cover.auto,Cover.run,EuclidStrip.correct,hp]
  by_contra! hh
  have he : losses p=Icc 1 (2^span p) :=
    filter_eq_self.mpr (by intro a ha;simpa using hh a ha)
  have ht := rate (by omega : 36≤p.size)
  rw [he,Nat.card_Icc,Nat.add_sub_cancel] at ht
  have hs : 1<scale p := by unfold scale;omega
  exact (Nat.lt_irrefl _) ((Nat.mul_lt_mul_of_pos_right hs (by positivity : 0<2^span p)).trans_le
    (ht.trans (by simp)))

end BitRace.PlusTrace.Solo

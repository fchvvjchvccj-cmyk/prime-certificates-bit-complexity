import RaceCoverComposite

/-! 外部给出的部分分解必须先验真。此处以第七轮判据作为可替换的素因子核验器。 -/
namespace BitRace.PlusTrace.Cover
variable {n r a : ℕ} {l : List ℕ}

def valid (n r : ℕ) (l : List ℕ) :=
  decide (n-1=r*l.prod) && l.all EuclidStrip.decideAll

theorem valid_iff : valid n r l=true ↔ Part n r l := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,EuclidStrip.correct]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.split,h.prime⟩⟩

def verify (n r : ℕ) (l : List ℕ) (a : ℕ) :=
  valid n r l && quick n r l a

theorem certified (h : verify n r l a=true) : n.Prime := by
  rw [verify,Bool.and_eq_true,valid_iff,quick_eq] at h
  exact sound h.1 h.2

/-- 完全不信任候选来源。无效或不足时，改走确定性选取。 -/
def useHint (n r : ℕ) (l : List ℕ) (a : ℕ) :=
  if n.size<36 ∨ a=0 ∨ n≤a then run n a
  else if 16*n.size*volume n r l ≤ n-1 && valid n r l then quick n r l a
  else run n a

theorem hintSafe (h : useHint n r l a=true) : n.Prime := by
  unfold useHint at h
  split at h
  · rw [run_eq] at h;exact safe h
  · split at h
    next hc =>
      rw [Bool.and_eq_true] at hc
      rw [quick_eq] at h
      exact sound (valid_iff.mp hc.2) h
    · rw [run_eq] at h;exact safe h

theorem hintSpec (hb : 36 ≤ n.size) (r : ℕ) (l : List ℕ) :
    ∃ s t, Part n s t ∧ Enough n s t ∧
      ∀ a, useHint n r l a=check n s t a := by
  by_cases hv : (decide (16*n.size*volume n r l ≤ n-1) && valid n r l)=true
  · rw [Bool.and_eq_true] at hv
    obtain ⟨he,hv⟩ := hv
    refine ⟨r,l,valid_iff.mp hv,by unfold Enough;exact of_decide_eq_true he,?_⟩
    intro a
    rw [useHint]
    split
    next h =>
      rw [run_eq,choose,ite_eq_right (by omega : ¬n.size<36),ite_eq_left (by omega : a=0 ∨ n≤a)]
      symm
      apply Bool.eq_false_iff.mpr
      intro hx
      have hn : 2^35 ≤ n := Nat.lt_size.mp (by omega)
      obtain ⟨_,ha,hl,_⟩ := (spec (by omega : 0<n)).mp hx
      omega
    · simp only [he,hv,Bool.and_self,ite_true,quick_eq]
  · refine ⟨_,_,(parts_spec hb).1,(parts_spec hb).2,?_⟩
    intro a
    simp only [useHint,ite_eq_right hv,ite_self,run_eq,choose_eq hb]

open Finset
theorem hintRate [Fact n.Prime] (hb : 36 ≤ n.size) (r : ℕ) (l : List ℕ) :
    (8*n.size-1)*2^n.size ≤ 16*n.size*
      ((range (2^n.size)).filter fun a => useHint n r l a=true).card := by
  obtain ⟨s,t,hp,he,h⟩ := hintSpec hb r l
  have hm : Set.MapsTo (fun x : ZMod n => x.val) (↑(winners n s t))
      (↑((range (2^n.size)).filter fun a => useHint n r l a=true)) := by
    intro x hx
    rw [Finset.mem_coe,mem_filter,h]
    exact ⟨mem_range.mpr ((ZMod.val_lt x).trans (Nat.lt_size_self _)),(mem_filter.mp hx).2⟩
  apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card_of_injOn _ hm (ZMod.val_injective _).injOn))
  have hh : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
  have ht := rate hb hp he
  have hu := Nat.mul_le_mul_left (8*n.size-1) hh
  have hx : 2^n.size = 2^(n.size-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hx]
  nlinarith only [hu,ht]

end BitRace.PlusTrace.Cover

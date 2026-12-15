import RaceFoldWord

/-! 只有新编码确实更短才切换。单因子未选中时完整保留旧分支。 -/
namespace BitRace.PlusTrace.Fold
open Solo Finset

def useWidth (b D : ℕ) := width b D 0
def pick (n : ℕ) :=
  match Solo.select n with
  | none => Solo.length n
  | some c =>
    let b := n.size
    if room b c.E.size 0 (depth b c.E.size 0) then
      min (Solo.length n) (useWidth b c.E.size)
    else Solo.length n

theorem bounds (n : ℕ) : 0 < pick n ∧ pick n ≤ Solo.length n := by
  have hl := (length_bound n).1
  unfold pick
  cases Solo.select n with
  | none => exact ⟨hl,le_rfl⟩
  | some c =>
    dsimp only
    split
    next hr => exact ⟨lt_min hl (fit hr).pos,min_le_left _ _⟩
    · exact ⟨hl,le_rfl⟩

theorem reduced {n : ℕ} {c : Job} (he : Solo.select n=some c)
    (hb : 192≤n.size) (hq : n<c.Q^3) : pick n ≤ useWidth n.size c.E.size := by
  have he' := exponent (selected he).2.1 hq
  have hf := ready hb (D:=c.E.size) (by unfold limit;omega) (Nat.zero_le 7)
  simp only [pick,he,ite_eq_left (show room n.size c.E.size 0 (depth n.size c.E.size 0) from hf.room)]
  exact min_le_right _ _

def missed (p : ℕ) := (Icc 1 (2^pick p)).filter fun a => accept p a=false

theorem misses {p : ℕ} [Fact p.Prime] (hb : 36≤p.size) :
    scale p*(missed p).card ≤ 2^pick p := by
  by_cases hm : pick p=Solo.length p
  · unfold missed
    rw [hm];exact miss_bound hb
  obtain ⟨c,he,hf⟩ : ∃ c, Solo.select p=some c ∧
      Fits p.size c.E.size (pick p) 0 (depth p.size c.E.size 0) := by
    unfold pick at hm ⊢
    cases he : Solo.select p with
    | none => rw [he] at hm;exact False.elim (hm rfl)
    | some c =>
      refine ⟨c,rfl,?_⟩
      rw [he] at hm
      dsimp only at hm ⊢
      split
      next hr =>
        rw [ite_eq_left hr] at hm
        rw [min_eq_right (le_of_not_ge (fun hl => hm (min_eq_left hl)))]
        exact fit hr
      next hr => rw [ite_eq_right hr] at hm;exact False.elim (hm rfl)
  have hc := (selected he).2.1
  apply Fold.rate hb hc.period le_rfl hf 1 one_ne_zero
  · rw [Nat.add_zero];exact filter_subset _ _
  · intro a ha
    obtain ⟨ha,hno⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp ha
    have hv : a<p := hu.trans_lt (hf.bound hb)
    rw [mul_one]
    by_contra h
    simp [accept,he,(prime_iff hc hl hv).mpr h] at hno

theorem found {p : ℕ} (hp : p.Prime) :
    ∃ a ∈ Icc 1 (2^pick p), accept p a=true := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hb : p.size<36
  · refine ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.one_le_pow _ _ (by decide)⟩,?_⟩
    simp [accept,select,hb,Cover.auto,Cover.run,Strip.correct,hp]
  by_contra! hh
  have he : missed p=Icc 1 (2^pick p) :=
    filter_eq_self.mpr (by intro a ha;simpa using hh a ha)
  have ht := misses (by omega : 36≤p.size)
  rw [he,Nat.card_Icc,Nat.add_sub_cancel] at ht
  have hs : 1<scale p := by unfold scale;omega
  exact (Nat.lt_irrefl _) ((Nat.mul_lt_mul_of_pos_right hs (by positivity : 0<2^pick p)).trans_le
    (ht.trans (by simp)))

end BitRace.PlusTrace.Fold

import Mathlib

/-!
整数根证书只检查分割点与间隙的端点。实根和连续性只用于说明短证书一定存在。
核验条件全部用整数加减乘、比较和有限集合。
-/

namespace BitRace.EF.Criterion.Window

open Polynomial Finset

variable {P : ℤ[X]} {l h D x : ℕ}

/-- 前向差分，不需除法。 -/
noncomputable def delta (P : ℤ[X]) := taylor 1 P - P

noncomputable def value (P : ℤ[X]) (x : ℕ) : ℤ := P.eval (x : ℤ)

theorem delta_value (P : ℤ[X]) (x : ℕ) :
    value (delta P) x = value P (x + 1) - value P x := by
  simp [delta, value, taylor_eval]

theorem degree_delta (hd : P.natDegree ≤ D + 1) : (delta P).natDegree ≤ D := by
  by_cases h : delta P = 0
  · simp [h]
  have ht : taylor 1 P ≠ 0 := by
    intro he
    have hp : P = 0 := taylor_injective 1 (by rw [he, map_zero])
    exact h (by simp [hp, delta])
  have hs : (delta P).degree < (taylor 1 P).degree :=
    degree_sub_lt_left (degree_taylor _ _) ht (leadingCoeff_taylor _ _)
  rw [degree_taylor] at hs
  have := natDegree_lt_natDegree h hs
  omega

/-- 两端同号，允许有零。 -/
def Agree (a b : ℤ) : Prop := (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)

/-- 两端同号，排除零。 -/
def StrictSign (a b : ℤ) : Prop := (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)

def Track (l h : ℕ) : ℕ → ℤ[X] → Prop
  | 0, _ => True
  | j + 1, P => Agree (value (delta P) l) (value (delta P) h) ∧ Track l h j (delta P)

def SafeGap (P : ℤ[X]) (D l h : ℕ) : Prop :=
  StrictSign (value P l) (value P h) ∧ Track l h D P

/-- 对各阶差分从高到低应用离散单调性。 -/
theorem between (hd : P.natDegree ≤ D) (hs : Track l h D P) (hl : l ≤ x) (hh : x ≤ h) :
    (value P l ≤ value P x ∧ value P x ≤ value P h) ∨
    (value P h ≤ value P x ∧ value P x ≤ value P l) := by
  induction D generalizing P x with
  | zero =>
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    simp [value]
  | succ D ih =>
    rw [Track] at hs
    have he (y : ℕ) (hy : y ∈ Set.Icc l h) := ih (degree_delta hd) hs.2 hy.1 hy.2
    have h₁ : l ∈ Set.Icc l h := ⟨le_rfl, hl.trans hh⟩
    have h₂ : x ∈ Set.Icc l h := ⟨hl, hh⟩
    have h₃ : h ∈ Set.Icc l h := ⟨hl.trans hh, le_rfl⟩
    rcases hs.1 with hpos | hneg
    · have hm : MonotoneOn (value P) (Set.Icc l h) := by
        apply monotoneOn_of_le_succ Set.ordConnected_Icc
        intro y _ hy _
        have hy' : 0 ≤ value (delta P) y := by have := he y hy; omega
        rw [delta_value] at hy'
        exact sub_nonneg.mp hy'
      exact Or.inl ⟨hm h₁ h₂ hl, hm h₂ h₃ hh⟩
    · have hm : AntitoneOn (value P) (Set.Icc l h) := by
        apply antitoneOn_of_succ_le Set.ordConnected_Icc
        intro y _ hy _
        have hy' : value (delta P) y ≤ 0 := by have := he y hy; omega
        rw [delta_value] at hy'
        exact sub_nonpos.mp hy'
      exact Or.inr ⟨hm h₂ h₃ hh, hm h₁ h₂ hl⟩

theorem safe_ne_zero (hd : P.natDegree ≤ D) (hs : SafeGap P D l h)
    (hl : l ≤ x) (hh : x ≤ h) : value P x ≠ 0 := by
  have := between hd hs.2 hl hh
  rcases hs.1 with h' | h' <;> omega

/-- 只记录实根的下取整，一个实根至多贡献一个分割点。 -/
noncomputable def marks (P : ℤ[X]) : Finset ℕ := by
  classical
  exact ((P.map (Int.castRingHom ℝ)).roots.toFinset).image fun r => ⌊r⌋₊

private theorem marks_card (P : ℤ[X]) : (marks P).card ≤ P.natDegree := by
  unfold marks
  refine card_image_le.trans ?_
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

theorem strict_of_no_marks (hp : P ≠ 0) (hl : l ≤ h)
    (h₀ : ∀ x ∈ marks P, l ≤ x → x ≤ h → False) :
    StrictSign (value P l) (value P h) := by
  classical
  let f := P.map (Int.castRingHom ℝ)
  have hf : f ≠ 0 := by
    intro he
    exact hp ((Polynomial.map_eq_zero_iff (f := Int.castRingHom ℝ)
      (by exact Int.cast_injective)).mp he)
  have he (x : ℕ) : f.eval (x : ℝ) = (value P x : ℝ) := by
    simp [f, value]
  have hno (r : ℝ) (hr : r ∈ Set.Icc (l : ℝ) h) (hv : f.eval r = 0) : False := by
    apply h₀ ⌊r⌋₊ _ (Nat.le_floor hr.1) (Nat.floor_le_of_le hr.2)
    exact mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hv), rfl⟩
  by_contra hn
  unfold StrictSign at hn
  have h₁ : (l : ℝ) ≤ h := by exact_mod_cast hl
  have h₂ : (value P l ≤ 0 ∧ 0 ≤ value P h) ∨ (value P h ≤ 0 ∧ 0 ≤ value P l) := by omega
  rcases h₂ with hh | hh
  · have h₃ : (0 : ℝ) ∈ Set.Icc (f.eval (l : ℝ)) (f.eval (h : ℝ)) := by
      rw [he, he, Set.mem_Icc]
      exact_mod_cast hh
    obtain ⟨r, hr, hv⟩ := intermediate_value_Icc h₁ f.continuous.continuousOn h₃
    exact hno r hr hv
  · have h₃ : (0 : ℝ) ∈ Set.Icc (f.eval (h : ℝ)) (f.eval (l : ℝ)) := by
      rw [he, he, Set.mem_Icc]
      exact_mod_cast hh
    obtain ⟨r, hr, hv⟩ := intermediate_value_Icc' h₁ f.continuous.continuousOn h₃
    exact hno r hr hv

noncomputable def critical : ℕ → ℤ[X] → Finset ℕ
  | 0, P => marks P
  | j + 1, P => marks P ∪ critical j (delta P)

theorem critical_card (hd : P.natDegree ≤ D) :
    2 * (critical D P).card ≤ D * (D + 1) := by
  induction D generalizing P with
  | zero =>
    rw [critical]
    have := marks_card P
    omega
  | succ D ih =>
    rw [critical]
    nlinarith only [card_union_le (marks P) (critical D (delta P)),
      marks_card P, hd, ih (degree_delta hd)]

private theorem track_of_no_critical (hl : l ≤ h)
    (h₀ : ∀ x ∈ critical D P, l ≤ x → x ≤ h → False) : Track l h D P := by
  induction D generalizing P with
  | zero => exact trivial
  | succ D ih =>
    have ht : ∀ x ∈ critical D (delta P), l ≤ x → x ≤ h → False :=
      fun x hx => h₀ x (by rw [critical]; exact mem_union_right _ hx)
    refine ⟨?_, ih ht⟩
    by_cases he : delta P = 0
    · simp [he, Agree, value]
    have hm (x : ℕ) (hx : x ∈ marks (delta P)) : x ∈ critical D (delta P) := by
      cases D with
      | zero => exact hx
      | succ => rw [critical]; exact mem_union_left _ hx
    have hv := strict_of_no_marks he hl (fun x hx => ht x (hm x hx))
    unfold StrictSign at hv
    unfold Agree
    omega

/-- 证书给出少数断点。每个断点如果是根就执行实际除数检查。
    相邻断点中间的非空整数区间只检查两个端点。 -/
def Chart (P : ℤ[X]) (D l h : ℕ) (test : ℕ → Prop) (S : Finset ℕ) : Prop :=
  l ∈ S ∧ h ∈ S ∧ 2 * S.card ≤ D * (D + 1) + 4 ∧
  (∀ x ∈ S, l ≤ x ∧ x ≤ h ∧ (value P x = 0 → test x)) ∧
  ∀ a ∈ S, ∀ b ∈ S, a + 1 < b → (∀ j ∈ S, a < j → j < b → False) →
    SafeGap P D (a + 1) (b - 1)

theorem chart_sound {test : ℕ → Prop} {S : Finset ℕ} (hd : P.natDegree ≤ D)
    (hc : Chart P D l h test S) (hl : l ≤ x) (hh : x ≤ h) (he : value P x = 0) : test x := by
  obtain ⟨h₁, h₂, _, ht, hg⟩ := hc
  by_cases hx : x ∈ S
  · exact (ht _ hx).2.2 he
  let A := S.filter (· ≤ x)
  let B := S.filter (x ≤ ·)
  have hA : A.Nonempty := ⟨l, mem_filter.mpr ⟨h₁, hl⟩⟩
  have hB : B.Nonempty := ⟨h, mem_filter.mpr ⟨h₂, hh⟩⟩
  let a := A.max' hA
  let b := B.min' hB
  obtain ⟨ha, ha'⟩ := mem_filter.mp (show a ∈ A from A.max'_mem hA)
  obtain ⟨hb, hb'⟩ := mem_filter.mp (show b ∈ B from B.min'_mem hB)
  have hax := ha'.lt_of_ne (fun e => hx (e ▸ ha))
  have hxb := hb'.lt_of_ne (fun e => hx (e.symm ▸ hb))
  have h₀ (j : ℕ) (hj : j ∈ S) (haj : a < j) (hjb : j < b) : False := by
    rcases le_total j x with h | h
    · exact haj.not_ge (A.le_max' _ (mem_filter.mpr ⟨hj, h⟩))
    · exact hjb.not_ge (B.min'_le _ (mem_filter.mpr ⟨hj, h⟩))
  exact (safe_ne_zero hd (hg a ha b hb (by omega) h₀) (by omega) (by omega) he).elim

theorem chart_exists {test : ℕ → Prop} (hp : P ≠ 0) (hd : P.natDegree ≤ D)
    (hl : l ≤ h) (ht : ∀ x, l ≤ x → x ≤ h → value P x = 0 → test x) :
    ∃ S, Chart P D l h test S := by
  let T := (critical D P).filter fun x => l ≤ x ∧ x ≤ h
  let S := insert l (insert h T)
  have hmem (x : ℕ) : x ∈ S ↔ x = l ∨ x = h ∨ x ∈ critical D P ∧ l ≤ x ∧ x ≤ h := by
    simp only [S, T, mem_insert, mem_filter]
  refine ⟨S, (hmem l).mpr (.inl rfl), (hmem h).mpr (.inr (.inl rfl)), ?_, ?_, ?_⟩
  · have h₁ := critical_card hd
    have h₂ : T.card ≤ (critical D P).card := card_filter_le _ _
    have h₃ : S.card ≤ (insert h T).card + 1 := card_insert_le _ _
    have h₄ := card_insert_le h T
    omega
  · intro x hx
    have h := (hmem x).mp hx
    exact ⟨by omega, by omega, ht x (by omega) (by omega)⟩
  · intro a ha b hb hab hgap
    have ha' := (hmem a).mp ha
    have hb' := (hmem b).mp hb
    have h₀ (x : ℕ) (hx : x ∈ critical D P) (h₁ : a + 1 ≤ x) (h₂ : x ≤ b - 1) : False :=
      hgap x ((hmem x).mpr (.inr (.inr ⟨hx, by omega, by omega⟩))) (by omega) (by omega)
    refine ⟨strict_of_no_marks hp (by omega) ?_, track_of_no_critical (by omega) h₀⟩
    intro x hx
    apply h₀ x
    cases D with
    | zero => exact hx
    | succ => rw [critical]; exact mem_union_left _ hx

end BitRace.EF.Criterion.Window

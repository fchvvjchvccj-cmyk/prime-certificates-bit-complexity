import BitRace.EF.Criterion.Signs

/-! 同时扫描全部非零前向差分。只细分两端有零或异号的闭区间，
    全部活跃区间数只由次数决定。实根集合只参与这个数量界的证明。 -/

namespace BitRace.EF.Criterion.Window

open Finset Polynomial

variable {P : ℤ[X]} {l h D x d : ℕ}

def SomeLevel (test : ℤ[X] → Prop) : ℕ → ℤ[X] → Prop
  | 0, P => test P
  | j + 1, P => test P ∨ SomeLevel test j (delta P)

theorem first_level {test : ℤ[X] → Prop} (hp : test P) : SomeLevel test D P := by
  cases D with
  | zero => exact hp
  | succ => exact Or.inl hp

/-- 只保留左端零点和严格异号的单位区间。右端零点归下一格。 -/
def Edge (x : ℕ) (P : ℤ[X]) : Prop :=
  P ≠ 0 ∧ ¬ StrictSign (value P x) (value P (x + 1)) ∧
    (value P (x + 1) = 0 → value P x = 0)

def Event (D : ℕ) (P : ℤ[X]) (x : ℕ) := SomeLevel (Edge x) D P

def Flag (D : ℕ) (P : ℤ[X]) (l h : ℕ) :=
  SomeLevel (fun Q => Q ≠ 0 ∧ ¬ StrictSign (value Q l) (value Q h)) D P

private theorem edge_mark (he : Edge x P) : x ∈ marks P := by
  classical
  let f := P.map (Int.castRingHom ℝ)
  have hf : f ≠ 0 := by
    intro h
    exact he.1 ((Polynomial.map_eq_zero_iff (f := Int.castRingHom ℝ)
      (by exact Int.cast_injective)).mp h)
  have hv (a : ℕ) : f.eval (a : ℝ) = (value P a : ℝ) := by simp [f, value]
  have h : (value P x ≤ 0 ∧ 0 ≤ value P (x + 1)) ∨
      (value P (x + 1) ≤ 0 ∧ 0 ≤ value P x) := by
    have := he.2.1
    unfold StrictSign at this
    omega
  have hr : ∃ r ∈ Set.Icc (x : ℝ) ((x + 1 : ℕ) : ℝ), f.eval r = 0 := by
    have hl : (x : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by simp
    rcases h with hh | hh
    · apply intermediate_value_Icc hl f.continuous.continuousOn
      rw [hv, hv, Set.mem_Icc]
      exact_mod_cast hh
    · apply intermediate_value_Icc' hl f.continuous.continuousOn
      rw [hv, hv, Set.mem_Icc]
      exact_mod_cast hh
  obtain ⟨r, hr, hz⟩ := hr
  refine mem_image.mpr ?_
  rcases hr.2.eq_or_lt with ht | ht
  · rw [ht, hv, Int.cast_eq_zero] at hz
    exact ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hf).mpr ((hv x).trans
      (by rw [he.2.2 hz, Int.cast_zero]))), Nat.floor_natCast _⟩
  · exact ⟨r, Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hz),
      (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hr.1)).mpr ⟨hr.1, by simpa using ht⟩⟩

theorem event_critical (he : Event D P x) : x ∈ critical D P := by
  induction D generalizing P with
  | zero => exact edge_mark he
  | succ j ih =>
    rw [critical]
    rcases he with h | h
    · exact mem_union_left _ (edge_mark h)
    · exact mem_union_right _ (ih h)

theorem flag_located (hl : l ≤ h) (hf : Flag D P l h) :
    ∃ x ∈ critical D P, l ≤ x ∧ x ≤ h := by
  have base (Q : ℤ[X]) (hq : Q ≠ 0 ∧ ¬ StrictSign (value Q l) (value Q h)) :
      ∃ x ∈ marks Q, l ≤ x ∧ x ≤ h := by
    by_contra! ht
    exact hq.2 (strict_of_no_marks hq.1 hl (fun a ha hl' hh => (ht a ha hl').not_ge hh))
  induction D generalizing P with
  | zero => exact base P hf
  | succ j ih =>
    rw [critical]
    rcases hf with hf | hf
    · obtain ⟨x, hx, ht⟩ := base P hf
      exact ⟨x, mem_union_left _ hx, ht⟩
    · obtain ⟨x, hx, ht⟩ := ih hf
      exact ⟨x, mem_union_right _ hx, ht⟩

/-- 不同下标的同宽闭格至多在端点共用一个标记。 -/
theorem frontier_card (hd : P.natDegree ≤ D) (hd' : 0 < d) {S : Finset ℕ}
    (hf : ∀ i ∈ S, Flag D P (i * d) (i * d + d)) :
    S.card ≤ D * (D + 1) := by
  let T := critical D P
  have hs : S ⊆ T.image (· / d) ∪ T.image (fun x => x / d - 1) := by
    intro i hi
    obtain ⟨a, ha, hl, hu⟩ := flag_located (Nat.le_add_right _ _) (hf i hi)
    have h₁ := (Nat.le_div_iff_mul_le hd').mpr hl
    have h₂ : a / d ≤ i + 1 := (Nat.div_le_iff_le_mul hd').mpr (by rw [Nat.add_mul]; omega)
    by_cases h : a / d = i
    · exact mem_union_left _ (mem_image.mpr ⟨a, ha, h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨a, ha, by omega⟩)
  have ht : 2 * T.card ≤ D * (D + 1) := critical_card hd
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (by rw [← two_mul]; exact ht)))

private theorem track_of_no_flag (hn : ¬ Flag D P l h) : Track l h D P := by
  induction D generalizing P with
  | zero => exact trivial
  | succ j ih =>
    have h₀ : ¬ Flag j (delta P) l h := fun h => hn (.inr h)
    refine ⟨?_, ih h₀⟩
    by_cases hnz : delta P = 0
    · simp [hnz, value, Agree]
    have hs : StrictSign (value (delta P) l) (value (delta P) h) :=
      of_not_not fun he => h₀ (first_level ⟨hnz, he⟩)
    unfold StrictSign at hs
    unfold Agree
    omega

/-- 单位区间中的有效标记在任何祖先格上都不会被剪去。 -/
theorem event_flag (hd : P.natDegree ≤ D) (hl : l ≤ x) (hh : x < h) (he : Event D P x) :
    Flag D P l h := by
  by_contra hn
  have edge_false {j : ℕ} {Q : ℤ[X]} (hq : Q.natDegree ≤ j) (ht : ¬ Flag j Q l h)
      (hx : Edge x Q) : False := by
    have hs : SafeGap Q j l h :=
      ⟨of_not_not fun h => ht (first_level ⟨hx.1, h⟩), track_of_no_flag ht⟩
    have ha := between hq hs.2 hl hh.le
    have hb := between hq hs.2 (show l ≤ x + 1 by omega) hh
    have h := hs.1
    apply hx.2.1
    unfold StrictSign at h ⊢
    omega
  induction D generalizing P with
  | zero => exact edge_false hd hn he
  | succ j ih =>
    rcases he with he | he
    · exact edge_false hd hn he
    · exact ih (degree_delta hd) he (fun h => hn (.inr h))

end BitRace.EF.Criterion.Window

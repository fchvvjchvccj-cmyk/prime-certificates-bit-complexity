import BitRace.EF.Criterion.Frontier

/-! 宽度依次为 B^r、B^(r−1)、…、1 的整数格。父结点由格的下标给出，
    一轮只保留带标志的子结点。只在最后一层把边界标记转成断点。 -/

namespace BitRace.EF.Criterion.Window

open Finset Polynomial

variable {P : ℤ[X]} {l h D x d B r : ℕ} {A : Finset ℕ}

def children (B : ℕ) (A : Finset ℕ) := A.biUnion fun a => (range B).image (fun i => a * B + i)

theorem mem_children (hb : 0 < B) : x ∈ children B A ↔ x / B ∈ A := by
  constructor
  · intro h
    obtain ⟨a, ha, hx⟩ := mem_biUnion.mp h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    rw [Nat.div_eq_of_lt_le (k := a) (by omega) (by
      have := mem_range.mp hv
      rw [Nat.add_mul]
      omega)]
    exact ha
  · intro h
    refine mem_biUnion.mpr ⟨x / B, h, mem_image.mpr ⟨x % B, mem_range.mpr (Nat.mod_lt _ hb), ?_⟩⟩
    rw [Nat.mul_comm, Nat.div_add_mod]

open scoped Classical in
noncomputable def next (D : ℕ) (P : ℤ[X]) (B d : ℕ) (A : Finset ℕ) :=
  (children B A).filter (fun i => Flag D P (i * d) (i * d + d))

theorem next_card (hd : P.natDegree ≤ D) (hd' : 0 < d) :
    (next D P B d A).card ≤ D * (D + 1) := by
  classical
  exact frontier_card hd hd' (fun _ hi => (mem_filter.mp hi).2)

open scoped Classical in
noncomputable def descend (D : ℕ) (P : ℤ[X]) (B : ℕ) : ℕ → Finset ℕ → Finset ℕ
  | 0, A => A.filter (Event D P)
  | j + 1, A => descend D P B j (next D P B (B ^ j) A)

/-- 精确不变量。初始格覆盖的所有标记且只有这些标记会出现在最后一层。 -/
theorem mem_descend (hd : P.natDegree ≤ D) (hb : 0 < B) :
    x ∈ descend D P B r A ↔ x / B ^ r ∈ A ∧ Event D P x := by
  classical
  induction r generalizing A with
  | zero => simp [descend]
  | succ j ih =>
    rw [descend, ih, next, mem_filter, mem_children hb, Nat.div_div_eq_div_mul, ← pow_succ]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, event_flag hd (Nat.div_mul_le_self _ _) (Nat.lt_div_mul_add
        (by positivity)) h.2⟩, h.2⟩⟩

noncomputable def cuts (D : ℕ) (P : ℤ[X]) (B r l h : ℕ) : Finset ℕ :=
  insert l (insert h ((descend D P B r {0}).filter (fun j => l ≤ j ∧ j ≤ h)))

theorem mem_cuts (hd : P.natDegree ≤ D) (hb : 0 < B) (hh : h < B ^ r) :
    x ∈ cuts D P B r l h ↔ x = l ∨ x = h ∨ Event D P x ∧ l ≤ x ∧ x ≤ h := by
  rw [cuts, mem_insert, mem_insert, mem_filter, mem_descend hd hb, mem_singleton]
  apply or_congr_right
  apply or_congr_right
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Nat.div_eq_of_lt (h.2.2.trans_lt hh), h.1⟩, h.2⟩⟩

theorem cuts_card (hd : P.natDegree ≤ D) (hb : 0 < B) :
    2 * (cuts D P B r l h).card ≤ D * (D + 1) + 4 := by
  have hs : descend D P B r {0} ⊆ critical D P :=
    fun _ hx => event_critical ((mem_descend hd hb).mp hx).2
  let T := (descend D P B r {0}).filter (fun j => l ≤ j ∧ j ≤ h)
  have ht : T.card ≤ (critical D P).card := (card_filter_le _ _).trans (card_le_card hs)
  have h₁ : (cuts D P B r l h).card ≤ (insert h T).card + 1 := card_insert_le _ _
  have h₂ : (insert h T).card ≤ T.card + 1 := card_insert_le _ _
  have := critical_card hd
  omega

private theorem strict_of_empty (hp : P ≠ 0) (hl : l ≤ h)
    (he : ∀ i, l ≤ i → i ≤ h → ¬ Event D P i) :
    StrictSign (value P l) (value P h) := by
  have hn (i : ℕ) (hl' : l ≤ i) (hu : i ≤ h) : value P i ≠ 0 := by
    intro hz
    exact he i hl' hu (first_level ⟨hp, by simp [StrictSign, hz], fun _ => hz⟩)
  induction h, hl using Nat.le_induction with
  | base =>
    have := hn l le_rfl le_rfl
    unfold StrictSign
    omega
  | succ j hj ih =>
    have hs := ih (fun i hi hi' => he i hi (by omega)) (fun i hi hi' => hn i hi (by omega))
    have hs' : StrictSign (value P j) (value P (j + 1)) := by
      by_contra h
      exact he j hj (by omega) (first_level ⟨hp, h, fun h₀ =>
        ((hn _ (by omega) le_rfl) h₀).elim⟩)
    unfold StrictSign at hs hs' ⊢
    omega

private theorem track_of_empty (hl : l ≤ h) (he : ∀ i, l ≤ i → i ≤ h → ¬ Event D P i) :
    Track l h D P := by
  induction D generalizing P with
  | zero => exact trivial
  | succ j ih =>
    have hn : ∀ i, l ≤ i → i ≤ h → ¬ Event j (delta P) i :=
      fun i hi hi' hh => he i hi hi' (.inr hh)
    refine ⟨?_, ih hn⟩
    by_cases he₀ : delta P = 0
    · simp [he₀, Agree, value]
    have ht := strict_of_empty he₀ hl hn
    unfold StrictSign at ht
    unfold Agree
    omega

/-- 给出确定性生成的断点集。测试只需负责真正的整数根。 -/
theorem chart_generated {test : ℕ → Prop} (hp : P ≠ 0) (hd : P.natDegree ≤ D)
    (hb : 0 < B) (hl : l ≤ h) (hh : h < B ^ r)
    (ht : ∀ x, l ≤ x → x ≤ h → value P x = 0 → test x) :
    Chart P D l h test (cuts D P B r l h) := by
  have hm (x : ℕ) := mem_cuts (x := x) (l := l) hd hb hh
  refine ⟨(hm l).mpr (.inl rfl), (hm h).mpr (.inr (.inl rfl)), cuts_card hd hb, ?_, ?_⟩
  · intro i hi
    have := (hm i).mp hi
    exact ⟨by omega, by omega, ht i (by omega) (by omega)⟩
  · intro a ha b hu hab hgap
    have h₁ := (hm a).mp ha
    have h₂ := (hm b).mp hu
    have hn : ∀ i, a + 1 ≤ i → i ≤ b - 1 → ¬ Event D P i := by
      intro i hi hi' he
      exact hgap i ((hm i).mpr (.inr (.inr ⟨he, by omega, by omega⟩))) (by omega) (by omega)
    exact ⟨strict_of_empty hp (by omega) hn, track_of_empty (by omega) hn⟩

end BitRace.EF.Criterion.Window

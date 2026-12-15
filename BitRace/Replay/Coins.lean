import BitRace.Replay.InputCost
import BitRace.Replay.Tree

/-! Finite complete prefix codes and the expected cost of reaching a successful
word. The argument applies to the original generator, not just replay. -/
namespace BitRace.Replay

open InformationTheory

def meanBits (Z : Finset Bits) := Z.sum (fun z => weight z * (z.length : ℚ))

private def tails (Z : Finset Bits) (d : Bool) :=
  (Z.image List.tail).filter (fun z => d :: z ∈ Z)

private theorem mem_tails {Z : Finset Bits} {d : Bool} {z : Bits} :
    z ∈ tails Z d ↔ d :: z ∈ Z := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, h, rfl⟩, h⟩

private theorem kraft {Z : Finset Bits} (h : IsPrefixFree (↑Z : Set Bits)) :
    Z.sum weight ≤ 1 := by
  have real := h.finsetSum_one_div_card_pow_length_le_one
  simp only [Fintype.card_bool, Nat.cast_ofNat, div_pow, one_pow] at real
  rw [← Rat.cast_le (K := ℝ)]
  unfold weight
  push_cast
  exact real

private theorem realize_bounded (m : ℕ) (Z : Finset Bits)
    (size : ∀ z ∈ Z, List.length z ≤ m)
    (pf : IsPrefixFree (↑Z : Set Bits)) (mass : Z.sum weight = 1) :
    ∃ t : Tree, t.leaves = Z := by
  induction m generalizing Z with
  | zero =>
    have h : Z.Nonempty := by
      by_contra! h
      simp [h] at mass
    obtain ⟨z, hz⟩ := h
    have eq : z = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (size z hz))
    subst z
    exact ⟨.halt false, by
      rw [Tree.leaves]
      exact Finset.coe_injective (by simpa using (pf.eq_singleton_empty_of_empty_mem hz).symm)⟩
  | succ m ih =>
    by_cases empty : [] ∈ Z
    · exact ⟨.halt false, by
        rw [Tree.leaves]
        exact Finset.coe_injective (by simpa using (pf.eq_singleton_empty_of_empty_mem empty).symm)⟩
    have pref (d : Bool) : IsPrefixFree (↑(tails Z d) : Set Bits) := by
      intro u hu w hw h
      obtain ⟨s, rfl⟩ := h
      exact (List.cons.inj (pf _ (mem_tails.mp hu) _ (mem_tails.mp hw) ⟨s, rfl⟩)).2
    have split : Z = (tails Z false).image (List.cons false) ∪
        (tails Z true).image (List.cons true) := by
      ext z
      cases z with
      | nil => simp [empty]
      | cons d z => cases d <;> simp [mem_tails]
    have hd : Disjoint ((tails Z false).image (List.cons false))
        ((tails Z true).image (List.cons true)) := by
      rw [Finset.disjoint_left]
      rintro _ hx hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
      simp at hy
    have h₀ := kraft (pref false)
    have h₁ := kraft (pref true)
    rw [split, Finset.sum_union hd, Tree.branch_sum, Tree.branch_sum] at mass
    have bound (d : Bool) : ∀ z ∈ tails Z d, List.length z ≤ m := by
      intro z hz
      exact Nat.le_of_succ_le_succ (size _ (mem_tails.mp hz))
    obtain ⟨l, hl⟩ := ih _ (bound false) (pref false) (by linarith)
    obtain ⟨r, hr⟩ := ih _ (bound true) (pref true) (by linarith)
    exact ⟨.fork l r, by rw [Tree.leaves, hl, hr]; exact split.symm⟩

/-- Every finite complete leaf set is the leaf set of a full binary tree.
The labels are irrelevant to this representation. -/
theorem realize_code (Z : Finset Bits) (pf : IsPrefixFree (↑Z : Set Bits))
    (mass : Z.sum weight = 1) : ∃ t : Tree, t.leaves = Z :=
  realize_bounded (Z.sup List.length) Z (fun _ hz => Finset.le_sup hz) pf mass

private theorem mean_child (d : Bool) (t : Tree) :
    meanBits (t.leaves.image (List.cons d)) = (meanBits t.leaves + 1) / 2 := by
  unfold meanBits
  rw [Finset.sum_image (by intro x _ y _ h; exact (List.cons.inj h).2), ← t.mass_one,
      ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp only [weight, List.length_cons, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

private theorem mean_fork (l r : Tree) :
    meanBits (l.fork r).leaves = 1 + (meanBits l.leaves + meanBits r.leaves) / 2 := by
  have hd : Disjoint (l.leaves.image (List.cons false)) (r.leaves.image (List.cons true)) := by
    rw [Finset.disjoint_left]
    rintro _ hx hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
    simp at hy
  rw [Tree.leaves, meanBits, Finset.sum_union hd]
  change meanBits _ + meanBits _ = _
  rw [mean_child, mean_child]
  ring

theorem mean_nonneg (Z : Finset Bits) : 0 ≤ meanBits Z :=
  Finset.sum_nonneg fun z _ => mul_nonneg (EF.weight_pos z).le (Nat.cast_nonneg _)

/-- Reaching even a single word of length d forces at least
2(1−2⁻ᵈ) expected coin reads. Early exits on all other paths are allowed. -/
theorem mean_ge_word {t : Tree} {z : Bits} (hz : z ∈ t.leaves) :
    2 * (1 - weight z) ≤ meanBits t.leaves := by
  induction t generalizing z with
  | halt =>
    simp [Tree.leaves] at hz
    subst z
    simp [Tree.leaves, meanBits, weight]
  | tick _ ih => exact ih hz
  | fork l r ihl ihr =>
    rw [mean_fork]
    cases z with
    | nil => exact (Tree.nil_not_mem _ _ hz).elim
    | cons d z =>
      have hw : weight (d :: z) = weight z / 2 := by
        rw [weight, List.length_cons, pow_succ, weight]
        ring
      rw [hw]
      cases d
      · linarith [ihl (Tree.left_mem.mp hz), mean_nonneg r.leaves]
      · linarith [ihr (Tree.right_mem.mp hz), mean_nonneg l.leaves]

theorem mean_ge_success (P : EF.Candidate) {p : ℕ} (hp : p.Prime) :
    2 * (1 - (P.M.ok p).sum weight) ≤ meanBits (P.M.Z p) := by
  obtain ⟨z, hz⟩ := (P.generator p).2.2.2.1 hp
  obtain ⟨t, ht⟩ := realize_code (P.M.Z p) (P.generator p).2.1 (P.generator p).1
  have hw : weight z ≤ (P.M.ok p).sum weight :=
    Finset.single_le_sum (f := weight) (fun i _ => (EF.weight_pos i).le) hz
  have mem : z ∈ t.leaves := ht.symm ▸ (Finset.mem_filter.mp hz).1
  rw [← ht]
  linarith [mean_ge_word mem]

end BitRace.Replay

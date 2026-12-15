import BitRace.Replay.OrderSample

/-! Short bases via distinct rational ratios inside the root subgroup.
No factorization oracle or divisor bound is needed. -/

namespace BitRace.OrderSample
open Finset

private def heavy (A : Finset ℕ) (k : ℕ) :=
  (A ×ˢ A).filter (fun z => k < Nat.gcd z.1 z.2)

private def multiples (A : Finset ℕ) (g : ℕ) := A.filter (fun a => g ∣ a)

private theorem multiples_bound {A : Finset ℕ} {H : ℕ} (small : ∀ i ∈ A, 0 < i ∧ i < H)
    (k : ℕ) : (multiples A (k+1)).card * (k+1) ≤ H := by
  have spec (n : ℕ) (hn : n ∈ multiples A (k+1)) :
      1 ≤ n / (k+1) ∧ n / (k+1) ≤ H / (k+1) ∧ n / (k+1) * (k+1) = n := by
    obtain ⟨mem, dv⟩ := mem_filter.mp hn
    obtain ⟨pos, lt⟩ := small n mem
    exact ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [one_mul]; exact Nat.le_of_dvd pos dv),
      Nat.div_le_div_right lt.le, Nat.div_mul_cancel dv⟩
  apply (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mp
  rw [← Finset.card_range (H / (k+1))]
  apply card_le_card_of_injOn (fun n => n / (k+1) - 1)
  · intro n hn
    have := spec n hn
    exact mem_range.mpr (by dsimp; omega)
  · intro i hi j hj eq
    obtain ⟨hi', _, ei⟩ := spec i hi
    obtain ⟨hj', _, ej⟩ := spec j hj
    have same : i / (k+1) = j / (k+1) := by dsimp at eq; omega
    exact ei.symm.trans ((congrArg (· * (k+1)) same).trans ej)

/-- Counting pairs of common divisor > k by a telescoping upper bound. -/
private theorem heavy_bound {A : Finset ℕ} {H : ℕ}
    (small : ∀ i ∈ A, 0 < i ∧ i < H) (k : ℕ) : k * (heavy A k).card ≤ H^2 := by
  suffices ∀ n k : ℕ, H ≤ k+n → k * (heavy A k).card ≤ H^2 from this H k (by omega)
  intro n
  induction n with
  | zero =>
    intro j large
    have e : heavy A j = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨a,b⟩ mem
      obtain ⟨ab, high⟩ := mem_filter.mp mem
      obtain ⟨pos, low⟩ := small a (mem_product.mp ab).1
      have := Nat.le_of_dvd pos (Nat.gcd_dvd_left a b)
      exact (not_lt_of_ge (show Nat.gcd a b ≤ j by omega)) high
    simp [e]
  | succ n ih =>
    intro j large
    let B := multiples A (j+1)
    have sub : heavy A j ⊆ heavy A (j+1) ∪ (B ×ˢ B) := by
      rintro ⟨a,b⟩ mem
      obtain ⟨ab, high⟩ := mem_filter.mp mem
      change j < Nat.gcd a b at high
      by_cases h : j+1 < Nat.gcd a b
      · exact mem_union_left _ (mem_filter.mpr ⟨ab, h⟩)
      have eq : j+1 = Nat.gcd a b := by omega
      obtain ⟨ha, hb⟩ := mem_product.mp ab
      exact mem_union_right _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨ha, eq.symm ▸ Nat.gcd_dvd_left a b⟩,
         mem_filter.mpr ⟨hb, eq.symm ▸ Nat.gcd_dvd_right a b⟩⟩)
    have le := (card_le_card sub).trans (card_union_le _ _)
    rw [card_product] at le
    have sq : (B.card * (j+1))^2 ≤ H^2 := Nat.pow_le_pow_left (multiples_bound small j) 2
    have h₁ := Nat.mul_le_mul_left (j*(j+1)) le
    have h₂ := Nat.mul_le_mul_left j (ih (j+1) (by omega))
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < j+1)
    linarith only [h₁,h₂,sq, Nat.zero_le (j * B.card^2), Nat.zero_le (B.card^2)]

private theorem same_fraction {a b c d : ℕ} (pa : 0 < a) (pb : 0 < b)
    (eq : a*d = c*b) (common : Nat.gcd a b = Nat.gcd c d) : a = c ∧ b = d := by
  have h : Nat.gcd (a*d) (b*d) = Nat.gcd (c*b) (d*b) := by rw [eq, mul_comm b d]
  rw [Nat.gcd_mul_right, Nat.gcd_mul_right, ← common] at h
  have hd := Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left b pa) h
  subst d
  exact ⟨Nat.mul_right_cancel pb eq, rfl⟩

private theorem root_count {p u : ℕ} (hp : p.Prime) (hu : 0 < u)
    (R : Finset (ZMod p)) (roots : ∀ a ∈ R, a^u = 1) : R.card ≤ u := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra! lt
  have eq : (Polynomial.X ^ u : Polynomial (ZMod p)) = 1 := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
      (Subtype.val_injective (p := fun x => x ∈ R))
    · intro z
      simpa using roots z.val z.property
    · simp [lt]
  have deg := congrArg Polynomial.natDegree eq
  simp at deg
  omega

/-- If all chosen positive integers < H map to u-th roots modulo p,
and cross products lie below p, then their squared count is controlled
by a ratio term plus a large-gcd tail. -/
theorem ratio_bound {A : Finset ℕ} {p u H : ℕ} (hp : p.Prime) (hu : 0 < u)
    (fit : H^2 ≤ p) (small : ∀ i ∈ A, 0 < i ∧ i < H)
    (roots : ∀ i ∈ A, (i : ZMod p)^u = 1) (k : ℕ) :
    k * A.card^2 ≤ u * k^2 + H^2 := by
  let : Fact p.Prime := ⟨hp⟩
  let r := fun z : ℕ × ℕ => (z.1 : ZMod p) / z.2
  let R := (A ×ˢ A).image r
  have nr : R.card ≤ u := by
    apply root_count hp hu
    intro x hx
    obtain ⟨⟨a,b⟩, mem, rfl⟩ := mem_image.mp hx
    obtain ⟨ha, hb⟩ := mem_product.mp mem
    change ((a : ZMod p) / b)^u = 1
    rw [div_pow, roots a ha, roots b hb, div_one]
  have nz (n) (hn : n ∈ A) : (n : ZMod p) ≠ 0 := by
    obtain ⟨pos, le⟩ := small n hn
    intro eq
    have hh := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (by nlinarith : n < p), ZMod.val_zero] at hh
    omega
  have product (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) : a*b < p := by
    obtain ⟨pa, la⟩ := small a ha
    obtain ⟨pb, lb⟩ := small b hb
    exact (Nat.mul_lt_mul_of_pos_right la pb).trans_le
      ((Nat.mul_le_mul_left H lb.le).trans (by rw [← sq]; exact fit))
  let light := (A ×ˢ A).filter (fun z => Nat.gcd z.1 z.2 ≤ k)
  have nl : light.card ≤ (R ×ˢ Icc 1 k).card := by
    apply card_le_card_of_injOn (fun z => (r z, Nat.gcd z.1 z.2))
    · rintro ⟨a,b⟩ hx
      obtain ⟨hab, le⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hab,
        mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left b (small a (mem_product.mp hab).1).1, le⟩⟩
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hab).1
      obtain ⟨hc,hd⟩ := mem_product.mp (mem_filter.mp hcd).1
      have eqr : (a : ZMod p) / b = (c : ZMod p) / d := (Prod.mk.inj eq).1
      have he := (div_eq_div_iff (nz b hb) (nz d hd)).mp eqr
      rw [← Nat.cast_mul, ← Nat.cast_mul] at he
      have prod := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (product _ _ ha hd),
        ZMod.val_natCast_of_lt (product _ _ hc hb)] at prod
      obtain ⟨e,f⟩ := same_fraction (small a ha).1 (small b hb).1 prod (Prod.mk.inj eq).2
      exact Prod.ext e f
  rw [card_product, Nat.card_Icc] at nl
  have bound : light.card ≤ u*k := nl.trans (Nat.mul_le_mul nr (by omega))
  have sub : A ×ˢ A ⊆ light ∪ heavy A k := by
    intro x h
    rcases le_or_gt (Nat.gcd x.1 x.2) k with le | gt
    · exact mem_union_left _ (mem_filter.mpr ⟨h,le⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,gt⟩)
  have tot := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at tot
  linarith only [Nat.mul_le_mul_left k tot, Nat.mul_le_mul_left k bound, heavy_bound small k]

end BitRace.OrderSample

import BitRace.EF.Criterion.Moments
import BitRace.EF.Criterion.Seeds

/-! 只取第一枚恰为 W 位的素数作底数。全部概率均按有序字对的等权计数解释。 -/

namespace BitRace.EF.Criterion.Sampler

open Finset BitRace.EF.Criterion.Affine Seeds

variable {k s w z p q u : ℕ}

def encode (w : ℕ) (A : Finset ℕ) : Finset (ZMod (2 ^ w)) := A.image (fun a : ℕ => (a : ZMod (2 ^ w)))

private theorem digits {A : Finset ℕ} (h : A ⊆ primesAt w) :
    (encode w A).card = A.card ∧ ∀ a : ZMod (2 ^ w), a ∈ encode w A ↔ a.val ∈ A := by
  have he (a : ℕ) (ha : a ∈ A) : (a : ZMod (2 ^ w)).val = a :=
    ZMod.val_natCast_of_lt (Nat.size_le.mp (mem_primesAt.mp (h ha)).2.le)
  constructor
  · refine card_image_of_injOn ?_
    intro a ha b hb hab
    exact (he a ha).symm.trans ((congrArg ZMod.val hab).trans (he b hb))
  · intro a
    refine ⟨fun ha => ?_, fun ha => mem_image.mpr ⟨a.val, ha, ZMod.natCast_zmod_val a⟩⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    rwa [he b hb]

abbrev Coins (s w : ℕ) := Seed (2 ^ s) (2 ^ w)

def Works (p u s w : ℕ) (o : Coins s w) : Prop :=
  Strong (2 ^ s) (encode w (primesAt w)) (encode w (bad p u w)) o

noncomputable def exceptions (p u s w : ℕ) : Finset (Coins s w) :=
  failed (2 ^ s) (encode w (primesAt w)) (encode w (bad p u w))

theorem not_mem_iff {o : Coins s w} : o ∉ exceptions p u s w ↔ Works p u s w o := by
  classical
  simp [exceptions, failed, Works]

def entry (s w i : ℕ) (o : Coins s w) := (draw (2 ^ s) (2 ^ w) i o).val

/-- 首次命中的精确控制条件，没有假定可预知某个底数是否为坏底数。 -/
def First (s w : ℕ) (o : Coins s w) (i : ℕ) : Prop :=
  i < 2 ^ s ∧ entry s w i o ∈ primesAt w ∧ ∀ j < i, entry s w j o ∉ primesAt w

theorem first_works (hp : p.Prime) (hq : q.Prime) (hu : p = q * u + 1) (hw : 2 ^ w ≤ p)
    {o : Coins s w} (h : Works p u s w o) :
    ∃ i, First s w o i ∧ ExactOrder p q (entry s w i o ^ u % p) := by
  let I := (range (2 ^ s)).filter fun i => entry s w i o ∈ primesAt w
  have hi : I.Nonempty := by
    obtain ⟨i, hi, ha⟩ := h.1
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, ((digits (Subset.refl _)).2 _).mp ha⟩⟩
  let i := I.min' hi
  obtain ⟨h₁, h₂⟩ := mem_filter.mp (I.min'_mem hi)
  have hi' : i < 2 ^ s := mem_range.mp h₁
  refine ⟨i, ⟨hi', h₂, fun j hj hj' => hj.not_ge (I.min'_le j ?_)⟩, ?_⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (hj.trans hi'), hj'⟩
  · have hs : entry s w i o < p := (ZMod.val_lt _).trans_le hw
    refine (projection_iff hp hq hu (mem_primesAt.mp h₂).1.pos hs).mpr (fun ha => h.2 i hi' ?_)
    exact ((digits (show bad p u w ⊆ primesAt w from filter_subset _ _)).2 _).mpr
      (mem_filter.mpr ⟨h₂, ha⟩)

private theorem rates (hw : 32 ≤ w)
    (hbad : 2 ^ (2 * s) * (bad p u w).card < 12 * (primesAt w).card) :
    let A := encode w (primesAt w)
    let B := encode w (bad p u w)
    0 < rate A ∧ 1 / ((2 : ℚ) ^ s * rate A) + (2 : ℚ) ^ s * rate B <
      (6 * w + 12 : ℚ) / 2 ^ s := by
  let A := encode w (primesAt w)
  let B := encode w (bad p u w)
  have he : A.card = (primesAt w).card := (digits (Subset.refl _)).1
  have hb : B.card = (bad p u w).card := (digits (filter_subset _ _)).1
  have h₀ := primesAt_many hw
  rw [← he] at h₀
  have h₁ : 1 < 6 * w * rate A := by
    rw [rate, ← mul_div_assoc, one_lt_div (by positivity)]
    exact_mod_cast h₀
  have ha : 0 < rate A := pos_of_mul_pos_right (lt_trans zero_lt_one h₁) (by positivity)
  have h₂ : ((2 : ℚ) ^ s) ^ 2 * rate B < 12 := by
    rw [← he, ← hb, mul_comm 2 s, pow_mul] at hbad
    have hmax : A.card ≤ 2 ^ w := by simpa only [ZMod.card] using card_le_univ A
    rw [rate, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    exact_mod_cast hbad.trans_le (Nat.mul_le_mul_left 12 hmax)
  refine ⟨ha, ?_⟩
  change 1 / ((2 : ℚ) ^ s * rate A) + (2 : ℚ) ^ s * rate B < _
  rw [add_div]
  apply add_lt_add
  · field_simp
    linarith only [h₁]
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [h₂]

/-- 固定读两字。坏字对的比例严格小于 (6 W + 12) / 2^s。 -/
theorem failure_count (hk : 2 ≤ k) (hs : 0 < s) (hz : 24 * k * (2 * s) ≤ z)
    (hp : p.Prime) (hb : p.size ≤ 2 ^ ((2 * k + 2) * (2 * s)))
    (hc : 4 * k * z < p.size + 4 * k) (hn : p < (2 ^ z) ^ (4 * k))
    (hf : (2 ^ z) ^ (k + 2) ≤ q) (hu : p = q * u + 1)
    (he : w = seedWidth k (2 * s)) :
    2 ^ s * (exceptions p u s w).card < 2 ^ (2 * (s + w)) * (6 * w + 12) := by
  have hw : 32 ≤ w := by rw [he, seedWidth]; nlinarith
  have hbad : 2 ^ (2 * s) * (bad p u w).card < 12 * (primesAt w).card := by
    subst w
    exact sparse hk (by omega) hz hp hb hc hn hf hu hw
  obtain ⟨ha, hlt⟩ := rates hw hbad
  have h := failure_bound (L := 2 ^ s) (fun _ hd h => guard_dvd hd h.le) _
    (encode w (bad p u w)) ha
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  have h' := h.trans_lt (mul_lt_mul_of_pos_left hlt (by positivity : 0 < (2 ^ s * (2 : ℚ) ^ w) ^ 2))
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity), mul_comm _ ((2 : ℚ) ^ s),
    ← pow_add, ← pow_mul, mul_comm (s + w)] at h'
  unfold exceptions
  exact_mod_cast h'

end BitRace.EF.Criterion.Sampler

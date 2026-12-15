import BitRace.EF.Criterion.Order
import BitRace.EF.Criterion.Density

/-!
短选择字产生大素数阶投影。不同小素数子集的乘积在取模前互异，
且不超过选定的模数。这里用到的是整数唯一分解，不要求离散对数的分布假设。
-/

namespace BitRace.EF.Criterion.Seeds

open Finset Polynomial

variable {w p q u r s b z k h : ℕ}

def bad (p u w : ℕ) := (primesAt w).filter fun a => a ^ u ≡ 1 [MOD p]

private theorem base_info {a : ℕ} (ha : a ∈ bad p u w) :
    a.Prime ∧ a < 2 ^ w ∧ a ^ u ≡ 1 [MOD p] := by
  obtain ⟨h, h₁⟩ := mem_filter.mp ha
  obtain ⟨hp, hs⟩ := mem_primesAt.mp h
  exact ⟨hp, Nat.size_le.mp hs.le, h₁⟩

/-- 把坏底数的 r 元子集单射到 u 次单位根，避免假设独立的剩余类。 -/
theorem choose_bound (hp : p.Prime) (hu : 0 < u) (hr : (2 ^ w) ^ r < p) :
    (bad p u w).card.choose r ≤ u := by
  have : Fact p.Prime := ⟨hp⟩
  let P : (ZMod p)[X] := X ^ u - C 1
  let S := powersetCard r (bad p u w)
  let prod := fun T : Finset ℕ => ∏ a ∈ T, a
  have small (T : Finset ℕ) (ht : T ∈ S) : prod T < p := by
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
    have hh : prod T ≤ ∏ _a ∈ T, 2 ^ w :=
      prod_le_prod fun a ha => (base_info (hs ha)).2.1.le
    rw [prod_const, hc] at hh
    exact hh.trans_lt hr
  have back (T : Finset ℕ) (ht : T ∈ S) : (prod T).primeFactors = T :=
    Nat.primeFactors_prod fun _ ha => (base_info ((mem_powersetCard.mp ht).1 ha)).1
  classical
  rw [← card_powersetCard]
  refine le_trans (b := P.roots.toFinset.card) ?_ ?_
  · apply card_le_card_of_injOn (fun T => (prod T : ZMod p))
    · intro T ht
      have h₁ : (∏ a ∈ T, a ^ u) ≡ ∏ _a ∈ T, 1 [MOD p] :=
        Nat.ModEq.prod fun a ha => (base_info ((mem_powersetCard.mp ht).1 ha)).2.2
      rw [prod_pow, prod_const_one] at h₁
      have hz : (prod T : ZMod p) ^ u = 1 := power_one_iff.mpr h₁
      rw [mem_coe, Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hu 1)]
      change eval (prod T : ZMod p) P = 0
      simp [P, hz]
    · intro T hT V hV he
      have he' := ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt
        (small T hT) (small V hV)
      exact (back T hT).symm.trans ((congrArg Nat.primeFactors he').trans (back V hV))
  · refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    exact (natDegree_X_pow_sub_C _).le

/-- 简化成无需二项式系数的失败数界。 -/
theorem bad_bound (hp : p.Prime) (hu : 0 < u) (hr : (2 ^ w) ^ r < p)
    (hr₀ : 0 < r) (hs : u < (2 ^ s) ^ r) :
    (bad p u w).card ≤ 2 * r * 2 ^ s := by
  let B := (bad p u w).card
  have hc : B.choose r ≤ u := choose_bound hp hu hr
  have h₀ := Nat.pow_sub_le_descFactorial B r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h₀
  have ht := h₀.trans (Nat.mul_le_mul (Nat.factorial_le_pow r) hc)
  have h₁ := ht.trans_lt (Nat.mul_lt_mul_of_pos_left hs (by positivity))
  rw [← mul_pow, Nat.pow_lt_pow_iff_left hr₀.ne'] at h₁
  have hl : r ≤ r * 2 ^ s := Nat.le_mul_of_pos_right _ (by positivity)
  change B ≤ _
  rw [mul_assoc]
  omega

/-- 令 h 至少是 b 的位数除以 2k+2 的上取整。W = 8kh 位的试除上限为 2^(4kh)。 -/
def seedWidth (k h : ℕ) := 8 * k * h

private theorem exponents (hk : 2 ≤ k) (hh : 0 < h) (hz : 24 * k * h ≤ z)
    (hb : 4 * k * z < b + 4 * k) (hr : r = (b - 2) / seedWidth k h) :
    0 < r ∧ z * (3 * k - 2) ≤ ((6 * k - 3) * h) * r := by
  have hw : 0 < seedWidth k h := by unfold seedWidth; positivity
  have h₁ : b - 2 < (r + 1) * seedWidth k h :=
    (Nat.div_lt_iff_lt_mul hw).mp (by omega)
  unfold seedWidth at h₁
  have hz' : z ≤ 2 * h * r + 4 * h := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * k by omega)
    nlinarith only [hb, h₁, hk, Nat.le_mul_of_pos_right k hh, Nat.sub_add_cancel
      (show 2 ≤ b by nlinarith [show 1 < z by nlinarith [Nat.le_mul_of_pos_right (24 * k) hh]])]
  constructor
  · by_contra! h₀
    rw [Nat.eq_zero_of_le_zero h₀, mul_zero] at hz'
    nlinarith
  · have h₂ := Nat.mul_le_mul_left (6 * k - 3) hz'
    have h₃ : 6 * k - 3 + 3 = 6 * k := by omega
    have h₄ : 3 * k - 2 + 2 = 3 * k := by omega
    have h₅ := congrArg (· * h) h₃
    have h₆ := congrArg (· * z) h₃
    have h₇ := congrArg (· * z) h₄
    nlinarith only [h₂, h₅, h₆, h₇, hz, Nat.zero_le h]

/-- 限制在恰好 W 位的素数上，坏底数的比例严格小于 12 / 2^h。 -/
theorem sparse (hk : 2 ≤ k) (hh : 0 < h) (hz : 24 * k * h ≤ z)
    (hp : p.Prime) (hb : p.size ≤ 2 ^ ((2 * k + 2) * h))
    (hs : 4 * k * z < p.size + 4 * k) (hn : p < (2 ^ z) ^ (4 * k))
    (hf : (2 ^ z) ^ (k + 2) ≤ q) (hpu : p = q * u + 1)
    (hw : 32 ≤ seedWidth k h) :
    2 ^ h * (bad p u (seedWidth k h)).card < 12 * (primesAt (seedWidth k h)).card := by
  let w := seedWidth k h
  let r := (p.size - 2) / w
  let s := (6 * k - 3) * h
  have hu : 0 < u := Nat.pos_of_ne_zero fun he => hp.ne_one (by simp [hpu, he])
  have hr : w * r ≤ p.size - 2 := Nat.mul_div_le _ _
  have h₀ := exponents hk hh hz hs (r := r) rfl
  have hr' : 0 < r := h₀.1
  have hsmall : (2 ^ w) ^ r < p := by
    rw [← pow_mul]
    have hw' : 32 ≤ w := hw
    have hl : w ≤ w * r := Nat.le_mul_of_pos_right _ hr'
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : w * r < p.size - 1))
      (Nat.lt_size.mp (by omega))
  have hu' : u < (2 ^ s) ^ r := by
    have hl : u < (2 ^ z) ^ (3 * k - 2) := by
      apply Nat.lt_of_mul_lt_mul_left (a := (2 ^ z) ^ (k + 2))
      rw [← pow_add, show k + 2 + (3 * k - 2) = 4 * k by omega]
      exact (Nat.mul_le_mul_right _ hf).trans_lt (by omega)
    rw [← pow_mul] at hl ⊢
    exact hl.trans_le (Nat.pow_le_pow_right (by decide) h₀.2)
  have hn' := bad_bound hp hu hsmall hr' hu'
  have hsum : h + ((2 * k + 2) * h) + s = w := by
    have he := congrArg (· * h) (show 6 * k - 3 + 3 = 6 * k by omega)
    unfold s w seedWidth
    linarith only [he]
  have hcnt := primesAt_many hw
  change 2 ^ w < 6 * w * (primesAt w).card at hcnt
  change 2 ^ h * (bad p u w).card < 12 * (primesAt w).card
  apply Nat.lt_of_mul_lt_mul_left (a := w)
  calc
    _ ≤ w * (2 ^ h * (2 * r * 2 ^ s)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn')
    _ = 2 * (2 ^ h * (w * r) * 2 ^ s) := by ring
    _ ≤ 2 * (2 ^ h * 2 ^ ((2 * k + 2) * h) * 2 ^ s) := by
      have := hr.trans ((Nat.sub_le _ _).trans hb)
      gcongr
    _ = 2 * 2 ^ w := by rw [← pow_add, ← pow_add, hsum]
    _ < _ := by linarith only [hcnt]

end BitRace.EF.Criterion.Seeds

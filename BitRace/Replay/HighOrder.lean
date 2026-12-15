import BitRace.Replay.FactorThirteen
import BitRace.Replay.UniformShort

/-! A uniform lower bound above the square-root threshold. -/
namespace BitRace.ShortOrder
open Finset

/-- The extra b/256 bits will permit a cofactor to stay unfactored. -/
def height (b : ℕ) := (b+1)/2 + b/256

set_option maxRecDepth 4096 in
private theorem room_aux (b : ℕ) (hb : 131072 ≤ b) :
    7200*b.size ≤ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases small : b < 262144
    · have := (show b.size ≤ 18 from Nat.size_le.mpr small)
      omega
    have half := ih (b/2) (by omega) (by omega)
    have step : (b/2).size = b.size - 1 := by
      rw [← Nat.div2_val, ← Nat.size_eq_bits_len, Nat.div2_bits_eq_tail,
        List.length_tail, Nat.size_eq_bits_len]
    omega

theorem height_room {b : ℕ} (hb : 131072 ≤ b) :
    26 * (1 + b.size) + 13 * height b + 3 * (8532 + b) < 26 * WordScan.width b := by
  have := room_aux b hb
  unfold height WordScan.width
  omega

theorem ord_dvd {p x : ℕ} (hp : p.Prime) (hx : 0 < x) (lt : x < p) :
    orderOf (x : ZMod p) ∈ (p-1).divisors := by
  let : Fact p.Prime := ⟨hp⟩
  have ha : (x : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt hx lt ((ZMod.natCast_eq_zero_iff _ _).mp h)
  exact Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha),
    by have := hp.two_le; omega⟩

/-- Scaling all residues by one nonzero field element preserves the bound.
In particular a raw Montgomery word needs no conversion for sampling. -/
theorem scaled_count {p H : ℕ} (hp : p.Prime) (hb : 131072 ≤ p.size)
    (fit : H^2 ≤ p) (s : ZMod p) (hs : s ≠ 0)
    {A : Finset ℕ} (small : ∀ x ∈ A, 0 < x ∧ x < H)
    (bad : ∀ x ∈ A, orderOf ((x : ZMod p) * s) ≤ 2^(height p.size)) :
    2 * p.size * A.card < 2 ^ WordScan.width p.size := by
  have count : A.card^2 ≤ 2^(height p.size) * maxDiv p^3 := by
    refine scaled_square hp fit s hs A small ?_
    intro x hx
    obtain ⟨pos,lt⟩ := small _ hx
    have : Fact p.Prime := ⟨hp⟩
    have nz : (x : ZMod p) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt pos (by nlinarith : x < p) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    exact ⟨Nat.mem_divisors.mpr
      ⟨orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (mul_ne_zero nz hs)),
        by have := hp.two_le; omega⟩,bad x hx⟩
  have scale : 2 * p.size ≤ 2 ^ (1 + p.size.size) := by
    rw [pow_add, pow_one]
    exact Nat.mul_le_mul_left _ (Nat.lt_size_self _).le
  have high : (2 * p.size * A.card)^26 < (2 ^ WordScan.width p.size)^26 := by
    calc
      _ = (2 * p.size)^26 * (A.card^2)^13 := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 ^ (1 + p.size.size))^26 *
          (2 ^ height p.size * (maxDiv p)^3)^13 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left scale 26) (Nat.pow_le_pow_left count 13)
      _ = 2 ^ ((1 + p.size.size) * 26) *
          (2 ^ (height p.size * 13) * ((maxDiv p)^13)^3) := by
        rw [mul_pow, pow_right_comm (maxDiv p), ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ ((1 + p.size.size) * 26) *
          (2 ^ (height p.size * 13) * (2 ^ (8532 + p.size))^3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (maxDiv_13 hp) 3))
      _ < _ := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
        apply Nat.pow_lt_pow_right (by decide : 1 < 2)
        have := height_room hb
        omega
  exact lt_of_not_ge fun h => high.not_ge (Nat.pow_le_pow_left h 26)

theorem square_count {p : ℕ} (hp : p.Prime) (hb : 131072 ≤ p.size)
    {A : Finset ℕ} (small : ∀ x ∈ A, 0 < x ∧ x < 2 * 2^WordScan.width p.size)
    (bad : ∀ x ∈ A, orderOf (x : ZMod p) ≤ 2^(height p.size)) :
    2 * p.size * A.card < 2 ^ WordScan.width p.size := by
  have : Fact p.Prime := ⟨hp⟩
  apply scaled_count hp hb (cross_products (by omega)) 1 one_ne_zero small
  simpa only [mul_one] using bad

/-- The success obligation now only covers exceptionally large orders. -/
def HighHits {S : Type} (B : WordScan.Backend S) (p : ℕ) :=
  ∀ z : Bits, z.length = WordScan.width p.size →
    2^(height p.size) < orderOf (OrderSample.base z : ZMod p) → B.yes p z = true

theorem square_rate {S : Type} (B : WordScan.Backend S) {p : ℕ} (hp : p.Prime)
    (hb : 131072 ≤ p.size) (hit : HighHits B p) :
    2 * (p.size : ℚ) * (1 - (B.tree p).mass) < 1 := by
  let D := (B.tree p).bad
  let A := D.image OrderSample.base
  have len (z : Bits) (hz : z ∈ D) := (B.leaf p z).mp (mem_filter.mp hz).1
  have small (x : ℕ) (hx : x ∈ A) : 0 < x ∧ x < 2 * 2^WordScan.width p.size := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    have sz : (OrderSample.base z).size = WordScan.width p.size + 1 := by
      rw [← Nat.size_eq_bits_len, OrderSample.base_bits, List.length_append, len z hz]
      rfl
    rw [mul_comm, ← pow_succ]
    exact ⟨StackSaving.prepend_pos z Nat.one_pos, Nat.size_le.mp sz.le⟩
  have bad (x : ℕ) (hx : x ∈ A) : orderOf (x : ZMod p) ≤ 2^(height p.size) := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    by_contra! good
    exact (mem_filter.mp hz).2 (((B.spec p z (len z hz)).2).trans (hit z (len z hz) good))
  have count := square_count hp hb small bad
  have card : A.card = D.card := card_image_of_injective D OrderSample.base_inj
  rw [card] at count
  apply OrderSample.rare (u := D.card) le_rfl
  intro z hz
  rw [len z hz]
  exact Nat.size_le.mpr count

end BitRace.ShortOrder

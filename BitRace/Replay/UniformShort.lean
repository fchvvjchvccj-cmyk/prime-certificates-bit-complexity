import BitRace.Replay.OrderCount

/-! Uniform 3/8-rate sampler. For *every* prime input of at least 2048 bits,
only a 1/(2b) fraction of the fixed-width words can miss the variable-order
criterion. No lower bound on the largest prime factor of p-1 occurs. -/
namespace BitRace.ShortOrder

open Finset

private theorem enough (b : ℕ) (hb : 2048 ≤ b) :
    48 * b.size + 1444 ≤ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases small : b < 4096
    · have := (show b.size ≤ 12 from Nat.size_le.mpr small)
      omega
    have half := ih (b/2) (by omega) (by omega)
    have step : (b/2).size = b.size - 1 := by
      rw [← Nat.div2_val, ← Nat.size_eq_bits_len, Nat.div2_bits_eq_tail,
        List.length_tail, Nat.size_eq_bits_len]
    omega

theorem exponent_room {b : ℕ} (hb : 2048 ≤ b) :
    16 * (1 + b.size) + 8 * EF.Criterion.LargeOrder.radius b + 3 * (153 + b) <
      16 * WordScan.width b := by
  have := enough b hb
  unfold EF.Criterion.LargeOrder.radius WordScan.width
  omega

theorem cross_products {p : ℕ} (hb : 2048 ≤ p.size) :
    (2 * 2^WordScan.width p.size)^2 ≤ p := by
  have room : 2 + WordScan.width p.size * 2 ≤ p.size - 1 := by
    unfold WordScan.width
    omega
  rw [mul_pow, ← pow_mul, ← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) room).trans (Nat.lt_size.mp (by omega))

/-- Uniform bound for every subset of the marked base interval consisting
of failed tests. Integer arithmetic is used throughout. -/
theorem uniform_count {p : ℕ} (hp : p.Prime) (hb : 2048 ≤ p.size)
    {A : Finset ℕ} (small : ∀ x ∈ A, 0 < x ∧ x < 2 * 2^WordScan.width p.size)
    (bad : ∀ x ∈ A, ¬ EF.Criterion.LargeOrder.Pass p x) :
    2 * p.size * A.card < 2 ^ WordScan.width p.size := by
  have count := miss_square hp (cross_products hb) A small bad
  have scale : 2 * p.size ≤ 2 ^ (1 + p.size.size) := by
    rw [pow_add, pow_one]
    exact Nat.mul_le_mul_left _ (Nat.lt_size_self _).le
  have high : (2 * p.size * A.card)^16 < (2 ^ WordScan.width p.size)^16 := by
    calc
      _ = (2 * p.size)^16 * (A.card^2)^8 := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 ^ (1 + p.size.size))^16 *
          (2 ^ EF.Criterion.LargeOrder.radius p.size * (maxDiv p)^3)^8 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left scale 16) (Nat.pow_le_pow_left count 8)
      _ = 2 ^ ((1 + p.size.size) * 16) *
          (2 ^ (EF.Criterion.LargeOrder.radius p.size * 8) * ((maxDiv p)^8)^3) := by
        rw [mul_pow, pow_right_comm (maxDiv p), ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ ((1 + p.size.size) * 16) *
          (2 ^ (EF.Criterion.LargeOrder.radius p.size * 8) * (2 ^ (153 + p.size))^3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (maxDiv_le hp) 3))
      _ < _ := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
        apply Nat.pow_lt_pow_right (by decide : 1 < 2)
        have := exponent_room hb
        omega
  exact lt_of_not_ge fun h => high.not_ge (Nat.pow_le_pow_left h 16)

/-- The strength of the short interval is independent of the back end.
Primality of sampled bases is not required. -/
theorem prime_iff_short {n : ℕ} (hb : 2048 ≤ n.size) :
    n.Prime ↔ ∃ x ∈ Ico (2 ^ WordScan.width n.size) (2 * 2^WordScan.width n.size),
      EF.Criterion.LargeOrder.test n x = true := by
  constructor
  · intro hp
    by_contra! fail
    let N := 2^WordScan.width n.size
    have pos : 0 < N := by unfold N; positivity
    have count := uniform_count hp hb (A := Ico N (2*N))
      (fun x h => ⟨pos.trans_le (mem_Ico.mp h).1,(mem_Ico.mp h).2⟩)
      (fun x hx pass => by
        have le := fail x hx
        rw [EF.Criterion.LargeOrder.test_iff.mpr pass] at le
        contradiction)
    rw [Nat.card_Ico, show 2*N-N=N by omega] at count
    exact count.not_ge (show N ≤ 2 * n.size * N by
      exact Nat.le_mul_of_pos_left _ (by omega))
  · rintro ⟨x,_,h⟩
    exact EF.Criterion.LargeOrder.sound (EF.Criterion.LargeOrder.test_iff.mp h)

/-- A single short-word coverage obligation replaces the alternate
large-prime-factor routes. The test, including all its internal costs,
has to be implemented by the supplied machine. -/
def Hits {S : Type} (B : WordScan.Backend S) (p : ℕ) :=
  ∀ z : Bits, z.length = WordScan.width p.size →
    EF.Criterion.LargeOrder.Pass p (OrderSample.base z) → B.yes p z = true

theorem rate {S : Type} (B : WordScan.Backend S) {p : ℕ} (hp : p.Prime)
    (hb : 2048 ≤ p.size) (hit : Hits B p) :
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
  have bad (x : ℕ) (hx : x ∈ A) : ¬ EF.Criterion.LargeOrder.Pass p x := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    intro good
    exact (mem_filter.mp hz).2 (((B.spec p z (len z hz)).2).trans (hit z (len z hz) good))
  have count := uniform_count hp hb small bad
  have card : A.card = D.card := card_image_of_injective D OrderSample.base_inj
  rw [card] at count
  apply OrderSample.rare (u := D.card) le_rfl
  intro z hz
  rw [len z hz]
  exact Nat.size_le.mpr count

end BitRace.ShortOrder

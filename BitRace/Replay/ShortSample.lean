import BitRace.Replay.OrderCost
import BitRace.Replay.Ratio

/-! A shorter single word by counting ordered pairs of failed samples.
Only the proof uses gcd, division and the bound on ratios. The core can
still generate one word of a known length and project its base once. -/

namespace BitRace.OrderSample
open Replay

theorem ratio_failure {p u d : ℕ} {t : Tree} (hp : p.Prime) (hu : 0 < u)
    (fit : (2 * 2^d)^2 ≤ p) (wide : 256 * p.size^4 * u < (2^d)^2)
    (len : ∀ z ∈ t.leaves, z.length = d)
    (failure : ∀ z ∈ t.bad, (base z : ZMod p)^u = 1) :
    2 * p.size * t.bad.card < 2^d := by
  let A := t.bad.image base
  have small (x : ℕ) (hx : x ∈ A) : 0 < x ∧ x < 2 * 2^d := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have sz : (base z).size = d + 1 := by
      rw [← Nat.size_eq_bits_len, base_bits, List.length_append, len z (Finset.mem_filter.mp hz).1]
      rfl
    refine ⟨StackSaving.prepend_pos _ Nat.one_pos, ?_⟩
    rw [mul_comm, ← pow_succ]
    exact Nat.size_le.mp sz.le
  have roots (x : ℕ) (hx : x ∈ A) : (x : ZMod p)^u = 1 := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact failure z hz
  have bound := ratio_bound hp hu fit small roots (32 * p.size^2)
  have ne : A.card = t.bad.card := Finset.card_image_of_injective _ base_inj
  rw [ne] at bound
  by_contra! le
  have sq := Nat.pow_le_pow_left le 2
  linarith only [sq, wide, bound]

/-- Exact interface for selecting a fixed word width. It need not be optimal. -/
def Fits (b p u d : ℕ) := (2 * 2^d)^2 ≤ p ∧ 256*b^4*u < (2^d)^2

theorem Fits.short {p u d : ℕ} (h : Fits p.size p u d) : d ≤ p.size - 2 := by
  have le : 2^(d+1) ≤ p := by
    rw [pow_succ, mul_comm]
    exact le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) h.1
  have := Nat.lt_size.mpr le
  omega

/-- A bit-length-only prescription for the k = 2, 3, 4 order thresholds. -/
def bitsFor (k b : ℕ) := (b - (b-1)/k + 8 + 4*b.size + 1)/2

theorem enough_log_room (b : ℕ) (hb : 256 ≤ b) : 16 * b.size + 52 ≤ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h : b < 512
    · have hs : b.size ≤ 9 := Nat.size_le.mpr h
      omega
    have half := ih (b/2) (by omega) (by omega)
    have step : (b/2).size = b.size - 1 := by
      rw [← Nat.div2_val, ← Nat.size_eq_bits_len, Nat.div2_bits_eq_tail, List.length_tail,
          Nat.size_eq_bits_len]
    omega

/-- Use a certified lower bound 2^j ≤ q, known from the chosen route. -/
def wordLength (b j : ℕ) := (b - j + 8 + 4*b.size + 1)/2

theorem wordLength_fit {p q u j : ℕ} (hb : 256 ≤ p.size) (rep : p = q*u+1)
    (hj : 12 + 4*p.size.size ≤ j) (order : 2^j ≤ q) :
    Fits p.size p u (wordLength p.size j) := by
  let b := p.size
  change 12 + 4*b.size ≤ j at hj
  change 256 ≤ b at hb
  have hu : 0 < u := by
    by_contra! bad
    have zero : u = 0 := by omega
    rw [zero, mul_zero, zero_add] at rep
    have : p.size ≤ 1 := Nat.size_le.mpr (by omega)
    omega
  have qlt : q < p := (Nat.le_mul_of_pos_right q hu).trans_lt (by omega)
  have jb : j ≤ b := (Nat.lt_size.mpr (order.trans qlt.le)).le
  have lo : 2^(b-1) ≤ p := Nat.lt_size.mp (by unfold b; omega)
  have hi : p < 2^b := Nat.lt_size_self p
  have cofactor : u < 2^(b-j) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^j)
    rw [← pow_add, Nat.add_sub_of_le jb]
    exact (Nat.mul_le_mul_right u order).trans_lt (by omega)
  let d := wordLength b j
  have size : b-j+8+4*b.size ≤ 2*d ∧ 2*d+2 ≤ b-1 := by
    change b-j+8+4*b.size ≤ 2*((b-j+8+4*b.size+1)/2) ∧
      2*((b-j+8+4*b.size+1)/2)+2 ≤ b-1
    omega
  constructor
  · change (2 * 2^d)^2 ≤ p
    rw [mul_pow, ← pow_mul, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2+d*2 ≤ b-1)).trans lo
  · change 256*b^4*u < (2^d)^2
    have bit := Nat.pow_le_pow_left (Nat.lt_size_self b).le 4
    calc
      _ < 256 * (2^b.size)^4 * 2^(b-j) :=
        (Nat.mul_le_mul_right u (Nat.mul_le_mul_left 256 bit)).trans_lt
          (Nat.mul_lt_mul_of_pos_left cofactor (by positivity))
      _ = 2^(b-j+8+4*b.size) := by
        rw [show 256 = (2 : ℕ)^8 by decide, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ (2^d)^2 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every prime order q with p ≤ q^k is large enough for the shorter
sampler from 256 bits on, for k = 2, 3, 4. -/
theorem bitsFor_fit {p q u k : ℕ} (hb : 256 ≤ p.size)
    (hk : 2 ≤ k) (k4 : k ≤ 4) (rep : p = q*u+1) (big : p ≤ q^k) :
    Fits p.size p u (bitsFor k p.size) := by
  let b := p.size
  let j := (b-1)/k
  have hj : 12 + 4*b.size ≤ j := by
    have h := enough_log_room b hb
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
    exact (Nat.mul_le_mul_left _ k4).trans (by omega)
  have lo : 2^(b-1) ≤ p := Nat.lt_size.mp (by unfold b; omega)
  have order : 2^j ≤ q := by
    by_contra! bad
    have smaller := Nat.pow_lt_pow_left bad (by omega : k ≠ 0)
    rw [← pow_mul] at smaller
    exact (smaller.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_mul_le_self (b-1) k)).trans lo)).not_ge big
  exact wordLength_fit hb rep hj order

def ShortPacket (p q u d : ℕ) (t : Tree) :=
  q.Prime ∧ p = q*u+1 ∧ Fits p.size p u d ∧
    (∀ z ∈ t.leaves, z.length = d) ∧
    (∀ z ∈ t.leaves, orderOf ((base z : ZMod p)^u) = q → t.accept z = true)

theorem short_spec {p q u d : ℕ} {t : Tree} (hp : p.Prime) (hb : 65 ≤ p.size)
    (packet : ShortPacket p q u d t) :
    (∀ z ∈ t.leaves, z.length ≤ p.size - 2) ∧
    2 * (p.size : ℚ) * (1 - t.mass) < 1 := by
  obtain ⟨hq, rep, fit, len, pass⟩ := packet
  have hu : 0 < u := Nat.pos_of_ne_zero (fun h => hp.ne_one (by simpa [h] using rep))
  have short (z) (hz : z ∈ t.leaves) := (len z hz).trans_le fit.short
  have failure (z) (hz : z ∈ t.bad) : (base z : ZMod p)^u = 1 := by
    obtain ⟨mem, reject⟩ := Finset.mem_filter.mp hz
    by_contra ne
    exact reject (pass z mem (order_projection hp hq rep
      (base_small (by omega : 2 ≤ p.size) (short z mem)).2 ne))
  have count := ratio_failure hp hu fit.1 fit.2 len failure
  refine ⟨short, rare (u := t.bad.card) le_rfl ?_⟩
  intro z hz
  rw [len z (Finset.mem_filter.mp hz).1]
  exact Nat.size_le.mpr count

end BitRace.OrderSample

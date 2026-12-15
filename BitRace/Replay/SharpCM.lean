import BitRace.Replay.Gap

/-! Lower envelopes with sharp additive constants. The corrections come
from the parity of every parent in the canonical path. -/
namespace BitRace.CM

/-- Three times the smooth part of the generator envelope. -/
def genEnvelope (b : ℕ) := 2 * b^2 + 15 * b + 27 * (b-4).size

/-- Three times the smooth part of the verifier envelope. -/
def verEnvelope (b : ℕ) := 2 * b^2 + 9 * b + 18 * (b-4).size

theorem size_step {b : ℕ} (h : 64 < b) :
    (b - 4).size = (q b - 4).size + 1 := by
  have p : 0 < (b - 4).size := Nat.size_pos.mpr (by omega)
  rw [show q b - 4 = (b - 4).div2 by rw [Nat.div2_val]; unfold q; omega]
  have e : ((b-4).div2).size = (b-4).size - 1 := by
    rw [← Nat.size_eq_bits_len, Nat.div2_bits_eq_tail, List.length_tail, Nat.size_eq_bits_len]
  omega

/-- Discrete bounds valid even at the base of the recurrence. -/
theorem envelope_le (b : ℕ) :
    genEnvelope b ≤ 3 * U b + 9314 ∧ verEnvelope b ≤ 3 * V b + 8876 := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h : b ≤ 64
    · have sz : (b - 4).size ≤ 6 := Nat.size_le.mpr (by omega)
      have sq := Nat.pow_le_pow_left h 2
      unfold genEnvelope verEnvelope
      omega
    have gt : 64 < b := by omega
    obtain ⟨gu, gv⟩ := ih (q b) (q_lt gt)
    have hi : b + 3 ≤ 2 * q b := by unfold q; omega
    have pr := Nat.mul_le_mul_left b hi
    have sq := Nat.pow_le_pow_left hi 2
    have sub : q b - 1 + 1 = q b := by omega
    have eq : b * (q b - 1) + b = b * q b := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, sub]
    unfold genEnvelope verEnvelope at *
    rw [U_step gt, V_step gt, size_step gt]
    constructor
    · linarith only [gu, hi, pr, sq]
    · linarith only [gv, hi, pr, sq, eq]

/-- These arbitrarily large bit lengths halve through odd parents down to 64. -/
def ray (j : ℕ) := 61 * 2 ^ j + 3

theorem ray_large (j : ℕ) : 64 ≤ ray j ∧ j < ray j := by
  have := Nat.lt_two_pow_self (n := j)
  unfold ray
  omega

/-- Both constants are attained simultaneously on the entire infinite ray. -/
theorem envelope_eq (j : ℕ) :
    genEnvelope (ray j) = 3 * U (ray j) + 9314 ∧
    verEnvelope (ray j) = 3 * V (ray j) + 8876 := by
  induction j with
  | zero =>
    rw [show ray 0 = 64 by decide, U_small le_rfl, V_small le_rfl]
    decide
  | succ j ih =>
    obtain ⟨gu, gv⟩ := ih
    have step : ray (j+1) + 3 = 2 * ray j := by unfold ray; rw [pow_succ]; ring
    have base := (ray_large j).1
    have gt : 64 < ray (j+1) := by omega
    have qstep : q (ray (j+1)) = ray j := by unfold q; omega
    have sub : ray j - 1 + 1 = ray j := by omega
    have eq : ray (j+1) * (ray j - 1) + ray (j+1) = ray (j+1) * ray j := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, sub]
    unfold genEnvelope verEnvelope at *
    rw [U_step gt, V_step gt, size_step gt, qstep]
    have pr := congrArg (fun x => ray (j+1) * x) step
    have sq := congrArg (fun x : ℕ => x ^ 2) step
    constructor
    · linarith only [gu, step, pr, sq]
    · linarith only [gv, step, pr, sq, eq]

end BitRace.CM

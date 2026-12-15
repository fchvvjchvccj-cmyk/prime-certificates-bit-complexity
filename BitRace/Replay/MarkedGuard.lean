import BitRace.Replay.MarkedLoader

/-! A bounded-exponent guard can reject many small-order words, including
adversarial composite inputs. Its real time is included in Core.work. -/
namespace BitRace.Marked
open EF.Criterion ShortOrder

variable {n a e : ℕ}

def screen (n a e : ℕ) : Bool := decide ((Binary.compute n a e).1 ≠ 1)

theorem screen_iff (hn : 1 < n) :
    screen n a e = false ↔ orderOf (a : ZMod n) ∣ e := by
  rw [screen, Binary.value, orderOf_dvd_iff_pow_eq_one, power_one_iff]
  simp [Nat.ModEq,Nat.mod_eq_of_lt hn]

theorem block_twelve (hn : 1 < n) (h : orderOf (a : ZMod n) ∣ 12) :
    screen n a 12 = false := (screen_iff hn).mpr h

theorem screen_pass (hn : 1 < n) (pos : 0 < e) (le : e ≤ 2^height n.size)
    (large : 2^height n.size < orderOf (a : ZMod n)) :
    screen n a e = true := by
  apply Bool.eq_true_of_not_eq_false
  rw [screen_iff hn]
  exact Nat.not_dvd_of_pos_of_lt pos (le.trans_lt large)

theorem small_block (hn : 1 < n) (k : ℕ) (pos : 0 < orderOf (a : ZMod n))
    (le : orderOf (a : ZMod n) ≤ k) :
    screen n a k.factorial = false :=
  (screen_iff hn).mpr (Nat.dvd_factorial pos le)

theorem screen_cost : Binary.calls 12 = 4 := by decide +kernel

/-- Excluding the parameterization of a family does not rule out other
bases of the same order. This guard rejects order dividing 12 directly. -/
theorem no_cube_or_fifth {n : ℕ} {z : Bits} (len : z.length = WordScan.width n.size) :
    (base z)^3 ≠ n+1 ∧ (base z^2+1)*(base z^3+1) ≠ n := by
  have lt := no_cube len
  constructor
  · exact lt.ne'
  · have le : (base z)^3+1 ≤ (base z^2+1)*(base z^3+1) := Nat.le_mul_of_pos_left _ (by omega)
    omega

end BitRace.Marked

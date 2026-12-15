import Init

/-!
# Verified periods for the terminal value of iterated modular squaring

The arithmetic reduction works with any proved return to one, not just an
order, primitive root, prime input, or an asserted exponent from a certificate.
No machine, input recognizer, run time or primality conclusion is asserted.
-/

namespace BitRace.EF.DyadicPeriod

/-- Start with the reduced input and take exactly d modular squares. -/
def squares (n x : Nat) : Nat → Nat
  | 0 => x % n
  | d + 1 => (squares n x d * squares n x d) % n

theorem squares_value (n x d : Nat) :
    squares n x d = x ^ (2 ^ d) % n := by
  induction d with
  | zero => simp [squares]
  | succ d ih =>
    have e : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [squares, ih, e, Nat.pow_add, Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- The hypothesis is a verified equality of remainders, not minimality. -/
theorem reduce_of_one {x n t : Nat} (period : x ^ t % n = 1 % n) (e : Nat) :
    x ^ e % n = x ^ (e % t) % n := by
  have hp (r : Nat) : (x ^ t) ^ r % n = 1 % n := by
    rw [Nat.pow_mod (x ^ t) r n, period, ← Nat.pow_mod 1 r n, Nat.one_pow]
  calc
    x ^ e % n = x ^ (e % t + t * (e / t)) % n :=
      congrArg (fun w : Nat => x ^ w % n) (Nat.mod_add_div e t).symm
    _ = x ^ (e % t) % n := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, hp, Nat.mod_mul_mod,
        Nat.mul_mod_mod, Nat.mul_one]

theorem return_of_dvd {n t : Nat} (hd : n ∣ 2 ^ t - 1) :
    2 ^ t % n = 1 % n := by
  calc
    2 ^ t % n = (2 ^ t - 1 + 1) % n :=
      congrArg (fun w : Nat => w % n) (Nat.sub_add_cancel (Nat.two_pow_pos t)).symm
    _ = 1 % n := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod]

theorem dyadic {n t : Nat} (hd : n ∣ 2 ^ t - 1) (z d : Nat) :
    squares n (2 ^ z) d = 2 ^ ((z * 2 ^ d) % t) % n := by
  rw [squares_value, ← Nat.pow_mul]
  exact reduce_of_one (return_of_dvd hd) _

/-- A checked multiplier relation also gives the canonical representative.
This upper-digit identity must not be replaced by an unreduced one-hot output
when the period exceeds the bit width of n. -/
theorem digit_of_factor {n q t j : Nat} (hn : 1 < n)
    (hf : n * q + 1 = 2 ^ t) (hj : j ≤ t) :
    2 ^ j % n = (n * (q % (2 ^ (t - j))) + 1) / (2 ^ (t - j)) := by
  let m := 2 ^ (t - j)
  have hm : 0 < m := Nat.two_pow_pos _
  have split : 2 ^ t = m * 2 ^ j := by
    unfold m
    rw [← Nat.pow_add, Nat.sub_add_cancel hj]
  have he : (n * (q % m) + 1) + m * (n * (q / m)) = m * 2 ^ j := by
    calc
      _ = n * (q % m + m * (q / m)) + 1 := by
        rw [Nat.mul_add, Nat.mul_left_comm n m, Nat.add_right_comm]
      _ = m * 2 ^ j := by rw [Nat.mod_add_div, hf, split]
  have hu : n * (q % m) + 1 < n * m := by
    have hw := Nat.mul_le_mul_left n (show q % m + 1 ≤ m from Nat.mod_lt q hm)
    rw [Nat.mul_succ] at hw
    omega
  have hy : (n * (q % m) + 1) / m < n := (Nat.div_lt_iff_lt_mul hm).2 hu
  have hd : (n * (q % m) + 1) / m + n * (q / m) = 2 ^ j := by
    rw [← Nat.add_mul_div_left _ _ hm, he, Nat.mul_div_cancel_left _ hm]
  calc
    2 ^ j % n = ((n * (q % m) + 1) / m + n * (q / m)) % n :=
      congrArg (fun w : Nat => w % n) hd.symm
    _ = _ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

/-- Concrete factor and positive period, still without any primality premise. -/
theorem factored {n q t : Nat} (hn : 1 < n) (ht : 0 < t)
    (hf : n * q + 1 = 2 ^ t) (z d : Nat) :
    let j := (z * 2 ^ d) % t
    squares n (2 ^ z) d = (n * (q % (2 ^ (t - j))) + 1) / (2 ^ (t - j)) := by
  have hd : n ∣ 2 ^ t - 1 := by
    exact ⟨q, by rw [← hf, Nat.add_sub_cancel]⟩
  exact (dyadic hd z d).trans
    (digit_of_factor hn hf (Nat.le_of_lt (Nat.mod_lt _ ht)))

/-- All-ones words of length at least two need no final subtraction. -/
theorem below {b j : Nat} (hb : 2 ≤ b) (hj : j < b) :
    2 ^ j < 2 ^ b - 1 := by
  have h₁ : 2 ^ j ≤ 2 ^ (b - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 1 < 2 ^ (b - 1) :=
    Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_pow (by omega : 0 < b - 1))
  have h₃ := Nat.two_pow_pred_add_two_pow_pred (w := b) (by omega)
  omega

theorem all_ones {b : Nat} (hb : 2 ≤ b) (z d : Nat) :
    squares (2 ^ b - 1) (2 ^ z) d = 2 ^ ((z * 2 ^ d) % b) := by
  rw [dyadic (t := b) (Nat.dvd_refl (2 ^ b - 1)) z d]
  exact Nat.mod_eq_of_lt (below hb (Nat.mod_lt _ (by omega)))

theorem terminal {b : Nat} (hb : 2 ≤ b) :
    squares (2 ^ b - 1) 2 b = 2 ^ (2 ^ b % b) := by
  simpa only [Nat.pow_one, Nat.one_mul] using all_ones hb 1 b

/-- Reducing by n - 1 without a verified period would already fail at n = 15. -/
theorem composite_control :
    squares 15 2 4 = 1 ∧ 2 ^ (2 ^ 4 % (15 - 1)) % 15 = 4 := by
  decide

end BitRace.EF.DyadicPeriod

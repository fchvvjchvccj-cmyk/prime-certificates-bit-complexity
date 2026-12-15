import BitRace.EF.TraceCouple

/-!
# The seven-residue lock for a single doubling trajectory

The shortcut is not valid with a free starting field. Here the seed
satisfies 7T + 13 = 0. The residue filter selects one actual prime
factor on which the unwanted zero is impossible. A unit test keeps
both projected drops on that same factor. No global cancellation in a
composite ring is involved. The divisor floors, window and paid traces
remain explicit. This is neither a generator nor a time bound.
-/

namespace BitRace.EF.TraceSeven

open TraceMeet

variable {R : Type} [CommRing R]

theorem second (x : R) : D x 2 = x ^ 2 - 2 := by
  rw [step x 0, show D x 1 = x by rfl, show D x 0 = 2 by rfl]
  ring

theorem third (x : R) : D x 3 = x ^ 3 - 3 * x := by
  rw [step x 1, second, show D x 1 = x by rfl]
  ring

/-- A zero at j coprime to three gives a cubic preimage, even when
the faithful quadratic construction itself is not a domain. -/
theorem preimage [Nontrivial R] (x : R) {j : ℕ} (miss : ¬ 3 ∣ j)
    (hit : D x j = 0) : ∃ y : R, D y 3 = x := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u * 3 = 4 * j + 1 ∨ u * 3 = 8 * j + 1 := by
    by_cases h : j % 3 = 2
    · exact ⟨(4 * j + 1) / 3, Or.inl (by omega)⟩
    · exact ⟨(8 * j + 1) / 3, Or.inr (by omega)⟩
  refine ⟨D x u, ?_⟩
  rw [compose]
  apply FreeTrace.withPair x
  intro S _ f inj a v unit sum
  have zero : a ^ j + v ^ j = 0 := by rw [← pair f unit sum, hit, map_zero]
  have both : a ^ j * v ^ j = 1 := by rw [← mul_pow, unit, one_pow]
  have pa : (a ^ j) ^ 2 = -1 := by linear_combination a ^ j * zero - both
  have pv : (v ^ j) ^ 2 = -1 := by linear_combination v ^ j * zero - both
  have one (z : S) (neg : (z ^ j) ^ 2 = -1) : z ^ (u * 3) = z := by
    have per : z ^ (4 * j) = 1 := by
      rw [show 4 * j = j * 2 * 2 by omega, pow_mul, pow_mul, neg, neg_sq, one_pow]
    rcases hu with h | h
    · rw [h, pow_succ, per, one_mul]
    · rw [h, pow_succ, show 8 * j = 4 * j * 2 by omega, pow_mul, per, one_pow, one_mul]
  apply inj
  rw [pair f unit sum, one a pa, one v pv, sum]

/-- A scalar polynomial substitution: q is any verified inverse of three. -/
theorem cubic {y q : R} (inv : 3 * q = 1) (seed : 7 * D y 3 + 13 = 0) :
    ∃ z : R, z ^ 3 + z ^ 2 - 2 * z - 1 = 0 := by
  rw [third] at seed
  let w := 7 * y ^ 2 + 7 * y - 15
  let z := q * w
  have wz : 3 * z = w := by dsimp only [z]; rw [← mul_assoc, inv, one_mul]
  have poly : w ^ 3 + 3 * w ^ 2 - 18 * w - 27 = 0 := by
    dsimp only [w]
    linear_combination 7 * (7 * y ^ 3 + 21 * y ^ 2 - 27) * seed
  rw [← wz] at poly
  have killed : (3 : R) ^ 3 * (z ^ 3 + z ^ 2 - 2 * z - 1) = 0 := by
    linear_combination poly
  refine ⟨z, ?_⟩
  calc
    _ = (3 * q) ^ 3 * (z ^ 3 + z ^ 2 - 2 * z - 1) := by rw [inv, one_pow, one_mul]
    _ = 0 := by rw [mul_pow, mul_comm ((3 : R) ^ 3), mul_assoc, killed, mul_zero]

/-- The scalar cubic gives a periodic trace. The two Bezout identities
at the four forbidden residues force seven to vanish in the base ring. -/
theorem periodic {z : R} (g : z ^ 3 + z ^ 2 - 2 * z - 1 = 0)
    {p : ℕ} (lo : 2 ≤ p % 7) (hi : p % 7 ≤ 5) (stable : D z p = z) :
    (7 : R) = 0 := by
  have e0 : D z 0 = 2 := rfl
  have e1 : D z 1 = z := rfl
  have e3 : D z 3 = 1 - z - z ^ 2 := by rw [third]; linear_combination g
  have e4 : D z 4 = D z 3 := by
    rw [step z 2, e3, second]
    linear_combination -g
  have e5 : D z 5 = D z 2 := by
    rw [step z 3, e4, e3, second]
    linear_combination -g
  have e6 : D z 6 = z := by rw [step z 4, e5, e4, third, second]; ring
  have e7 : D z 7 = 2 := by rw [step z 5, e6, e5, second]; ring
  have e8 : D z 8 = z := by rw [step z 6, e7, e6]; ring
  have per (u : ℕ) : D z (u + 7) = D z u := by
    induction u using Nat.twoStepInduction with
    | zero => exact e7.trans e0.symm
    | one => exact e8.trans e1.symm
    | more k h0 h1 =>
      rw [show k + 2 + 7 = k + 7 + 2 by omega, step z (k + 7),
        show k + 7 + 1 = k + 1 + 7 by omega, h1, h0, step z k]
  have slide (t : ℕ) : D z (p % 7 + 7 * t) = D z (p % 7) := by
    induction t with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
  have small := slide (p / 7)
  rw [Nat.mod_add_div, stable] at small
  rcases (show (p % 7 = 2 ∨ p % 7 = 5) ∨ (p % 7 = 3 ∨ p % 7 = 4) by omega) with h | h
  · have eq : D z 2 = z := by
      rcases h with h | h
      · rw [h] at small
        exact small.symm
      · rw [h, e5] at small
        exact small.symm
    rw [second] at eq
    linear_combination (2 * z ^ 2 - z - 6) * eq + (5 - 2 * z) * g
  · have eq : D z 3 = z := by
      rcases h with h | h
      · rw [h] at small
        exact small.symm
      · rw [h, e4] at small
        exact small.symm
    rw [third] at eq
    linear_combination (-z ^ 2 - 3 * z + 3) * eq + (z ^ 2 + 2 * z - 7) * g

theorem locked {p j : ℕ} (hp : p.Prime) (lo : 2 ≤ p % 7) (hi : p % 7 ≤ 5)
    (miss : ¬ 3 ∣ j) {q x : ZMod p} (inv : 3 * q = 1)
    (seed : 7 * x + 13 = 0) : D x j ≠ 0 := by
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  intro bad
  obtain ⟨y, hy⟩ := preimage x miss bad
  obtain ⟨z, hz⟩ := cubic (y := y) inv (by rw [hy, seed])
  have stable : D z p = z := by
    apply FreeTrace.withPair z
    intro S _ f inj a v unit sum
    apply inj
    rw [pair f unit sum, ← MersenneThree.frobSum hp f, sum, FreeTrace.fixed hp f]
  have zero : (7 : ZMod p) = 0 := periodic hz lo hi stable
  have d : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp (by rw [Nat.cast_ofNat]; exact zero)
  have := (Nat.dvd_prime (show Nat.Prime 7 by decide)).mp d
  omega

/-- Signs are closed under products, including repeated prime factors. -/
theorem signs {n : ℕ} (pos : 0 < n)
    (all : ∀ p : ℕ, p.Prime → p ∣ n → p % 7 = 1 ∨ p % 7 = 6) :
    n % 7 = 1 ∨ n % 7 = 6 := by
  induction n using Nat.strongRecOn with | ind n ih
  by_cases one : n = 1
  · rw [one]
    decide
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd one
  have tail := ih (n / p) (Nat.div_lt_self pos hp.one_lt)
    (Nat.div_pos (Nat.le_of_dvd pos hd) hp.pos)
    (fun r pr dr => all r pr (Nat.dvd_trans dr (Nat.div_dvd_of_dvd hd)))
  have mult : p * (n / p) % 7 = 1 ∨ p * (n / p) % 7 = 6 := by
    rw [Nat.mul_mod]
    rcases all p hp hd with a | a <;> rcases tail with b | b <;> rw [a, b] <;> decide
  rwa [Nat.mul_div_cancel' hd] at mult

theorem localFactor {n : ℕ} (lo : 2 ≤ n % 7) (hi : n % 7 ≤ 5) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 2 ≤ p % 7 ∧ p % 7 ≤ 5 := by
  by_contra bad
  have good : n % 7 = 1 ∨ n % 7 = 6 := by
    apply signs (by omega)
    intro p hp hd
    have ne : ¬ 7 ∣ p := fun h => (by omega : ¬ 7 ∣ n) (Nat.dvd_trans h hd)
    by_contra out
    exact bad ⟨p, hp, hd, by omega, by omega⟩
  omega

theorem localZero {p : ℕ} (hp : p.Prime) {x y : ZMod p}
    (zero : x * y = 0) (ne : y ≠ 0) : x = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have both : p ∣ x.val * y.val := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, zero]
  have right : ¬ p ∣ y.val := by
    intro h
    exact ne ((ZMod.natCast_zmod_val y).symm.trans ((ZMod.natCast_eq_zero_iff _ p).mpr h))
  have left := (hp.dvd_mul.mp both).resolve_right right
  exact (ZMod.natCast_zmod_val x).symm.trans ((ZMod.natCast_eq_zero_iff _ p).mpr left)

theorem scaled [Nontrivial R] (x : R) (m l : ℕ) :
    D x (m * l) * D x (m * (l + 2)) =
      D x (m * (l + 2 + l)) + D x (m * 2) := by
  simpa only [compose] using projection (D x m) l

/-- At a genuine local factor, the folded equality forces the desired
branch. Neither p nor the auxiliary cubic root is a certificate field. -/
theorem unfoldAt {n k d : ℕ} (lo : 2 ≤ n % 7) (hi : n % 7 ≤ 5)
    (triple : 3 ∣ d) (take : d ∣ n + 1) (T : ZMod n) (seed : 7 * T + 13 = 0)
    (paid : D T (2 ^ k * (d + 2 + d)) + D T (2 ^ k * 2) = 0) :
    ∃ p : ℕ, p.Prime ∧ ∃ hd : p ∣ n,
      D (ZMod.castHom hd (ZMod p) T) (2 ^ k * d) = 0 := by
  obtain ⟨p, hp, hd, plo, phi⟩ := localFactor lo hi
  let f := ZMod.castHom hd (ZMod p)
  let : Fact (1 < n) := ⟨by omega⟩
  have three := Nat.dvd_trans triple take
  obtain ⟨q, hq⟩ := three
  have inv : (3 : ZMod p) * (q : ZMod p) = 1 := by
    have z := (ZMod.natCast_eq_zero_iff n p).mpr hd
    calc
      _ = ((3 * q : ℕ) : ZMod p) := by rw [Nat.cast_mul, Nat.cast_ofNat]
      _ = _ := by rw [← hq, Nat.cast_add, Nat.cast_one, z, zero_add]
  have miss : ¬ 3 ∣ 2 ^ k * (d + 2) := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with dv | dv
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dv)
    · omega
  have rhs : D (f T) (2 ^ k * (d + 2)) ≠ 0 := by
    apply locked hp plo phi miss inv
    have eq := congrArg f seed
    rw [map_add, map_mul, map_ofNat, map_ofNat, map_zero] at eq
    exact eq
  refine ⟨p, hp, hd, ?_⟩
  refine localZero hp ?_ rhs
  rw [← TraceCouple.transport f, ← TraceCouple.transport f, ← map_mul, scaled, paid, map_zero]

/-- The same M=2 hypotheses as TraceCouple, with the new lock and a unit
condition in place of global nonvanishing. This is a sufficient test only. -/
theorem certify {n k l A B : ℕ} (odd : Odd l)
    (lo : 2 ≤ n % 7) (hi : n % 7 ≤ 5) (triple : 3 ∣ l * (l + 2))
    (take : 2 ^ (k + 2) * (l * (l + 2)) ∣ n + 1)
    (left : ∀ u : ℕ, 1 < u → u ∣ l → A ≤ u)
    (right : ∀ u : ℕ, 1 < u → u ∣ l + 2 → B ≤ u)
    (low : 1 < 2 ^ (k + 2) * (A * B)) (cap : n < 3 * (2 ^ (k + 2) * (A * B) - 1) ^ 2)
    (first : ∀ j : ℕ, n + 1 ≠ j ^ 2) (second : ∀ j : ℕ, 8 * (n + 1) + 1 ≠ j ^ 2)
    (T : ZMod n) (seed : 7 * T + 13 = 0)
    (paid : D T (2 ^ k * (l * (l + 2) + 2 + l * (l + 2))) + D T (2 ^ k * 2) = 0)
    (linked : n.Coprime (D T (2 ^ k * (l + 2 + l)) + D T (2 ^ k * 2)).val) :
    n.Prime := by
  have big : 1 < n := by omega
  let : Fact (1 < n) := ⟨big⟩
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p, hp, hd, top⟩ := unfoldAt lo hi triple (Nat.dvd_trans (Nat.dvd_mul_left _ _) take)
    T seed paid
  let f := ZMod.castHom hd (ZMod p)
  have large : 2 < p := by
    have even : 2 ∣ n + 1 := Nat.dvd_trans
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (show 1 ≤ k + 2 by omega)) _) take
    have := hp.two_le
    by_contra bad
    have two : 2 ∣ n := (show p = 2 by omega) ▸ hd
    omega
  let c := D T (2 ^ k * (l + 2 + l)) + D T (2 ^ k * 2)
  have ne : f c ≠ 0 := by
    intro h
    have d : p ∣ c.val := by
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      rw [← map_natCast f, ZMod.natCast_zmod_val, h]
    have no : p ∣ 1 := by
      rw [← (show Nat.gcd n c.val = 1 from linked)]
      exact Nat.dvd_gcd hd d
    exact hp.not_dvd_one no
  have prod : D (f T) (2 ^ k * l) * D (f T) (2 ^ k * (l + 2)) ≠ 0 := by
    rw [← TraceCouple.transport, ← TraceCouple.transport, ← map_mul, scaled]
    exact ne
  obtain ⟨E, bound, dvd, sign⟩ := TraceCouple.bridge hp large odd (k := k) (f T)
    top (fun e => prod (by rw [e, zero_mul])) (fun e => prod (by rw [e, mul_zero])) left right
  exact window low cap first second big hp hd bound (Nat.dvd_trans dvd take) sign

end BitRace.EF.TraceSeven

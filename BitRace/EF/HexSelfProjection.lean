import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# A same-direction short check for adjacent Eisenstein labels

On a supplied norm-one element, applying the same short projection twice
tests two longer power identities at once.  Here the positive direction
of the endomorphism evaluates at n.  All powers below have natural
exponents.  This does not construct the element, certify a Frobenius
index, give a primality test or bound the cost of a machine.
-/

namespace BitRace.EF.HexSelfProjection

variable {G : Type*} [CommGroup G]

def project (s : G →* G) (u m : ℕ) (x : G) : G :=
  x ^ u * s x ^ m

/-- Cancel the power B on L-torsion without computing a modular inverse. -/
theorem cancelOnTorsion {x y : G} {B L : ℕ} (co : Nat.Coprime B L)
    (common : x ^ B = y ^ B) (period : x ^ L = y ^ L) : x = y := by
  have reduce (i j : ℕ) :
      x ^ i = y ^ i → x ^ j = y ^ j → x ^ Nat.gcd i j = y ^ Nat.gcd i j := by
    induction i, j using Nat.gcd.induction with
    | H0 j =>
      intro _ hj
      rw [Nat.gcd_zero_left, hj]
    | H1 i j _ ih =>
      intro hi hj
      rw [Nat.gcd_rec]
      refine ih ?_ hi
      have splitPower (z : G) : z ^ j = z ^ (j % i) * (z ^ i) ^ (j / i) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      rw [splitPower x, splitPower y, hi] at hj
      exact mul_right_cancel hj
  have eq := reduce B L common period
  rw [co.gcd_eq_one, pow_one, pow_one] at eq
  exact eq

/-- Removing the first projection is valid because every factor is a unit. -/
theorem fixed_iff (s : G →* G) {x : G} {u m A B : ℕ}
    (norm : x * s x * s (s x) = 1)
    (ha : u * u + A = u + m * m)
    (hb : m * u + u * m = m + B + m * m) :
    project s u m (project s u m x) = project s u m x ↔ x ^ A = s x ^ B := by
  have identity : project s u m (project s u m x) * x ^ A =
      project s u m x * s x ^ B := by
    calc
      _ = x ^ (u * u + A) * s x ^ (m * u + u * m) * s (s x) ^ (m * m) := by
        unfold project
        rw [map_mul, map_pow, map_pow, mul_pow, mul_pow,
          ← pow_mul x u u, ← pow_mul (s x) m u, ← pow_mul (s x) u m,
          ← pow_mul (s (s x)) m m, pow_add x, pow_add (s x)]
        ac_rfl
      _ = (project s u m x * s x ^ B) * (x * s x * s (s x)) ^ (m * m) := by
        unfold project
        rw [ha, hb, pow_add x, pow_add (s x), pow_add (s x), mul_pow, mul_pow]
        rw [mul_mul_mul_comm (x ^ u) (x ^ (m * m)) (s x ^ m * s x ^ B) (s x ^ (m * m)),
          ← mul_assoc (x ^ u) (s x ^ m) (s x ^ B),
          mul_assoc (x ^ u * s x ^ m * s x ^ B) (x ^ (m * m) * s x ^ (m * m))
            (s (s x) ^ (m * m))]
      _ = _ := by rw [norm, one_pow, mul_one]
  constructor
  · intro hit
    rw [hit] at identity
    exact mul_left_cancel identity
  · intro rel
    rw [rel] at identity
    exact mul_right_cancel identity

/-- The conjugate relation gives the exact norm exponent. -/
theorem normPower (s : G →* G) {x : G} {A B : ℕ}
    (norm : x * s x * s (s x) = 1) (rel : x ^ A = s x ^ B) :
    x ^ (A * A + A * B + B * B) = 1 := by
  have rot : s x ^ A = s (s x) ^ B := by
    simpa only [map_pow] using congrArg s rel
  have aa : x ^ (A * A) = s (s x) ^ (B * B) := by
    rw [pow_mul x, rel, ← pow_mul (s x) B A, Nat.mul_comm B A,
      pow_mul (s x) A B, rot, pow_mul (s (s x)) B B]
  have ab : x ^ (A * B) = s x ^ (B * B) := by
    rw [pow_mul x, rel, pow_mul (s x) B B]
  calc
    _ = (x * s x * s (s x)) ^ (B * B) := by
      rw [pow_add, pow_add, aa, ab, mul_pow, mul_pow]
      ac_rfl
    _ = _ := by rw [norm, one_pow]

/-- The relation B n = A + k L is an equality of natural numbers. -/
theorem reduceExponent {x : G} {n k A B L : ℕ} (link : B * n = A + k * L)
    (top : x ^ L = 1) : (x ^ n) ^ B = x ^ A := by
  rw [← pow_mul, Nat.mul_comm n B, link, pow_add, Nat.mul_comm k L,
    pow_mul x L k, top, one_pow, mul_one]

theorem selfTest (s : G →* G) {x : G} {n k u m A B L : ℕ}
    (norm : x * s x * s (s x) = 1)
    (ha : u * u + A = u + m * m)
    (hb : m * u + u * m = m + B + m * m)
    (size : L = A * A + A * B + B * B)
    (link : B * n = A + k * L) (co : Nat.Coprime B L) :
    project s u m (project s u m x) = project s u m x ↔
      x ^ L = 1 ∧ x ^ n = s x := by
  rw [fixed_iff s norm ha hb]
  constructor
  · intro rel
    have top : x ^ L = 1 := by rw [size]; exact normPower s norm rel
    refine ⟨top, cancelOnTorsion co ((reduceExponent link top).trans rel) ?_⟩
    rw [← pow_mul, Nat.mul_comm n L, pow_mul x L n, top, one_pow,
      ← map_pow, top, map_one]
  · rintro ⟨top, align⟩
    rw [← reduceExponent link top, align]

/-- With m = 2t + 5, both adjacent labels are odd.  The odd part of
the coefficient 2m is coprime to their product by 16 L = 9 mod m. -/
theorem stepCoprime (t : ℕ) (good : ¬ 3 ∣ 2 * t + 5) :
    Nat.Coprime (2 * (2 * t + 5))
      ((3 * t ^ 2 + 15 * t + 19) * (3 * t ^ 2 + 15 * t + 21)) := by
  apply Nat.coprime_mul_iff_left.mpr
  constructor
  · have even : 2 ∣ t * (t + 5) := by
      by_cases h : 2 ∣ t
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right (by omega : 2 ∣ t + 5) _
    obtain ⟨z, hz⟩ := even
    have shape : 3 * t ^ 2 + 15 * t + 19 = 2 * (3 * z + 9) + 1 := by
      calc
        _ = 3 * (t * (t + 5)) + 19 := by ring
        _ = _ := by rw [hz]; ring
    apply Nat.coprime_mul_iff_right.mpr
    constructor <;> apply Nat.prime_two.coprime_iff_not_dvd.mpr <;> omega
  · let L := (3 * t ^ 2 + 15 * t + 19) * (3 * t ^ 2 + 15 * t + 21)
    let m := 2 * t + 5
    have prod : 16 * L = m * (9 * m ^ 3 + 30 * m) + 9 := by
      unfold L m
      ring
    have full : Nat.Coprime m (16 * L) := by
      rw [prod, Nat.coprime_add_iff_right (show m ∣ m * (9 * m ^ 3 + 30 * m) from ⟨_, rfl⟩)]
      have h3 : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr good
      exact Nat.Coprime.pow_right 2 h3.symm
    exact full.of_dvd_right (show L ∣ 16 * L from ⟨16, Nat.mul_comm 16 L⟩)

/-- Odd m at least five is written 2t + 5.  The labels are
d = (3m² + 1)/4 and d + 2.  The window is the single exact relation
2mn = m² - u(u - 1) + k d(d + 2) with u = (m + 3)/2. -/
theorem adjacent (s : G →* G) {x : G} {n k : ℕ} (t : ℕ)
    (norm : x * s x * s (s x) = 1) (good : ¬ 3 ∣ 2 * t + 5)
    (link : 2 * (2 * t + 5) * n = 3 * t ^ 2 + 13 * t + 13 +
      k * ((3 * t ^ 2 + 15 * t + 19) * (3 * t ^ 2 + 15 * t + 21))) :
    project s (t + 4) (2 * t + 5) (project s (t + 4) (2 * t + 5) x) =
        project s (t + 4) (2 * t + 5) x ↔
      x ^ ((3 * t ^ 2 + 15 * t + 19) * (3 * t ^ 2 + 15 * t + 21)) = 1 ∧
      x ^ n = s x := by
  exact selfTest s (u := t + 4) (m := 2 * t + 5) norm (by ring) (by ring) (by ring)
    link (stepCoprime t good)

/-- The first admissible progression n = 121 mod 399. -/
theorem five (s : G →* G) {x : G} (v : ℕ) (norm : x * s x * s (s x) = 1) :
    project s 4 5 (project s 4 5 x) = project s 4 5 x ↔
      x ^ 399 = 1 ∧ x ^ (121 + 399 * v) = s x := by
  exact adjacent s (n := 121 + 399 * v) (k := 3 + 10 * v) 0 norm (by decide) (by ring)

end BitRace.EF.HexSelfProjection

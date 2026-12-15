import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
A trace-3 Lucas test on the auxiliary modulus p = 2^j - 1.

Only the fixed seed 3 is at issue here. This does not decide primality
of a separate input n, construct its certificate, or bound machine time.
A monic cyclotomic quotient gives an injective coefficient map even if
the quotient is not a field. No division by 2 or by a discriminant occurs.
-/

namespace BitRace.EF.MersenneThree

/-- D_{2^k}(3), given by the doubling rule. -/
def series (R : Type) [CommRing R] : ℕ → R
  | 0 => 3
  | k + 1 => series R k ^ 2 - 2

variable {R S : Type} [CommRing R] [CommRing S]

theorem atPower (T : ℕ → R) (base : T 1 = 3)
    (twice : ∀ i, T (i * 2) = T i ^ 2 - 2) (k : ℕ) :
    T (2 ^ k) = series R k := by
  induction k with
  | zero => rw [Nat.pow_zero, base, series]
  | succ k ih => rw [Nat.pow_succ, twice, ih, series]

theorem mapSeries (f : R →+* S) (k : ℕ) :
    f (series R k) = series S k := by
  induction k with
  | zero => rw [series, series, map_ofNat]
  | succ k ih => rw [series, series, map_sub, map_pow, ih, map_ofNat]

theorem paired {a v : R} (unit : a * v = 1) (base : a ^ 2 + v ^ 2 = 3) (k : ℕ) :
    series R k = a ^ (2 ^ (k + 1)) + v ^ (2 ^ (k + 1)) := by
  induction k with
  | zero => exact base.symm
  | succ k ih =>
    have hu : a ^ (2 ^ (k + 1)) * v ^ (2 ^ (k + 1)) = 1 := by
      rw [← mul_pow, unit, one_pow]
    rw [series, ih, Nat.pow_succ 2 (k + 1), pow_mul, pow_mul]
    linear_combination 2 * hu

theorem goldenTest {a : R} (root : a ^ 2 = a + 1) (k : ℕ) :
    series R k = 0 ↔ a ^ (2 ^ (k + 2)) = -1 := by
  have unit : a * (a - 1) = 1 := by linear_combination root
  have base : a ^ 2 + (a - 1) ^ 2 = 3 := by linear_combination 2 * root
  rw [paired unit base, Nat.pow_succ 2 (k + 1), pow_mul]
  let x := a ^ (2 ^ (k + 1))
  let y := (a - 1) ^ (2 ^ (k + 1))
  have h : x * y = 1 := by
    dsimp only [x, y]
    rw [← mul_pow, unit, one_pow]
  change x + y = 0 ↔ x ^ 2 = -1
  constructor
  · intro hz
    linear_combination x * hz - h
  · intro hz
    linear_combination y * hz - x * h

section Cyclotomic

open Polynomial

/-- A formal fifth root keeps coefficient equalities and inequalities faithful. -/
theorem withFifth (B : Type) [CommRing B] [Nontrivial B] {goal : Prop}
    (useRoot : ∀ (A : Type) [CommRing A] (f : B →+* A), Function.Injective f →
      ∀ y : A, y ^ 4 + y ^ 3 + y ^ 2 + y + 1 = 0 → goal) : goal := by
  let p : Polynomial B := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
  have bound : p.natDegree ≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [p, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    rw [ite_eq_right (show i ≠ 4 by omega), ite_eq_right (show i ≠ 3 by omega),
      ite_eq_right (show i ≠ 2 by omega), ite_eq_right (show 1 ≠ i by omega),
      ite_eq_right (show i ≠ 0 by omega)]
    simp
  have top : p.coeff 4 = 1 := by
    simp only [p, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    simp
  have hm : p.Monic := monic_of_natDegree_le_of_coeff_eq_one 4 bound top
  have hd : p.natDegree = 4 :=
    natDegree_eq_of_le_of_coeff_ne_zero bound (by rw [top]; exact one_ne_zero)
  let q := Ideal.Quotient.mk (Ideal.span {p})
  let f := q.comp (C : B →+* Polynomial B)
  refine useRoot _ f ?_ (q X) ?_
  · intro a b hab
    by_contra ne
    have z : Ideal.Quotient.mk (Ideal.span {p}) (C (a - b)) = 0 := by
      change f (a - b) = 0
      rw [map_sub, hab, sub_self]
    have le := hm.natDegree_le_of_dvd (C_ne_zero.mpr (sub_ne_zero.mpr ne))
      ((Ideal.Quotient.eq_zero_iff_dvd _ _).mp z)
    rw [hd, natDegree_C] at le
    omega
  · have z : q p = 0 := Ideal.Quotient.mk_singleton_self p
    simpa only [p, map_add, map_pow, map_one] using z

end Cyclotomic

/-- Binomial divisibility in a coefficient extension; the target may have zero divisors. -/
theorem frobSum {ℓ : ℕ} (hp : ℓ.Prime) (f : ZMod ℓ →+* R) (x y : R) :
    (x + y) ^ ℓ = x ^ ℓ + y ^ ℓ := by
  rw [add_pow, Finset.sum_range_succ,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp.pos)]
  · simp [add_comm]
  · intro i hi hi0
    have small := Finset.mem_range.mp hi
    have pos := Nat.pos_of_ne_zero hi0
    have hd : ℓ ∣ ℓ.choose i * i := by
      have h := Nat.add_one_mul_choose_eq (ℓ - 1) (i - 1)
      rw [Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel pos] at h
      rw [← h]
      exact dvd_mul_right _ _
    have d := (hp.dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt pos small)
    have hz : (ℓ.choose i : R) = 0 := by
      rw [← map_natCast f, (ZMod.natCast_eq_zero_iff _ _).mpr d, map_zero]
    rw [hz, mul_zero]

theorem powFifth {y : R} (hy : y ^ 5 = 1) (n : ℕ) : y ^ (n % 5) = y ^ n := by
  calc
    _ = y ^ (n % 5 + 5 * (n / 5)) := by rw [pow_add, pow_mul, hy, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

/-- The formal golden unit is fixed for residues ±1, sent to its negative
inverse for residues ±2. Characteristic five is handled separately. -/
theorem withGolden {ℓ : ℕ} (hp : ℓ.Prime) (odd : ℓ ≠ 2) (safe : ℓ ≠ 5)
    {goal : Prop} (useRoot : ∀ (A : Type) [CommRing A] (f : ZMod ℓ →+* A),
      Function.Injective f → ∀ a : A, a ^ 2 = a + 1 →
      ((a ^ ℓ = a ∧ (ℓ % 5 = 1 ∨ ℓ % 5 = 4)) ∨
        (a ^ ℓ = 1 - a ∧ (ℓ % 5 = 2 ∨ ℓ % 5 = 3))) → goal) : goal := by
  let : Fact (1 < ℓ) := ⟨hp.one_lt⟩
  apply withFifth (ZMod ℓ)
  intro A _ f inj y hy
  have h5 : y ^ 5 = 1 := by linear_combination (y - 1) * hy
  let a := -(y + y ^ 4)
  have root : a ^ 2 = a + 1 := by
    dsimp only [a]
    linear_combination hy + (2 + y ^ 3) * h5
  have hf : a ^ ℓ = -(y ^ (ℓ % 5) + (y ^ (ℓ % 5)) ^ 4) := by
    dsimp only [a]
    rw [(hp.odd_of_ne_two odd).neg_pow, frobSum hp f, ← pow_mul,
      Nat.mul_comm 4 ℓ, pow_mul, powFifth h5]
  have h0 : ℓ % 5 ≠ 0 := by
    intro he
    have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  refine useRoot A f inj a root ?_
  have cases5 : ℓ % 5 = 1 ∨ ℓ % 5 = 2 ∨ ℓ % 5 = 3 ∨ ℓ % 5 = 4 := by omega
  rcases cases5 with h | h | h | h
  · refine Or.inl ⟨?_, Or.inl h⟩
    rw [hf, h, pow_one]
  · refine Or.inr ⟨?_, Or.inl h⟩
    rw [hf, h, ← pow_mul, ← powFifth h5 (2 * 4), show (2 * 4 : ℕ) % 5 = 3 by decide]
    dsimp only [a]
    linear_combination -hy
  · refine Or.inr ⟨?_, Or.inr h⟩
    rw [hf, h, ← pow_mul, ← powFifth h5 (3 * 4), show (3 * 4 : ℕ) % 5 = 2 by decide]
    dsimp only [a]
    linear_combination -hy
  · refine Or.inl ⟨?_, Or.inr h⟩
    rw [hf, h, ← pow_mul, ← powFifth h5 (4 * 4), show (4 * 4 : ℕ) % 5 = 1 by decide,
      pow_one, add_comm]

theorem fiveFixed (k : ℕ) : series (ZMod 5) (k + 1) = 2 := by
  induction k with
  | zero =>
    rw [series, series]
    decide
  | succ k ih =>
    rw [series, ih]
    ring

theorem exactOrder {a : R} {j : ℕ} (neg : (-1 : R) ≠ 1)
    (test : a ^ (2 ^ j) = -1) : orderOf a = 2 ^ (j + 1) := by
  apply Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two
  · intro h
    exact neg (test.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.pow_succ 2 j, pow_mul, test, neg_sq, one_pow]

theorem negativeUnit {a : R} {ℓ : ℕ} (root : a ^ 2 = a + 1)
    (flip : a ^ ℓ = 1 - a) : a ^ (ℓ + 1) = -1 := by
  rw [pow_succ, flip]
  linear_combination -root

/-- Every odd prime factor seeing the zero must account for the entire
modulus. The two Frobenius alternatives are kept distinct. -/
theorem localOrder {j ℓ : ℕ} (big : 3 ≤ j) (hp : ℓ.Prime) (odd : 2 < ℓ)
    (lt : ℓ < 2 ^ j) (hit : series (ZMod ℓ) (j - 2) = 0) :
    ℓ + 1 = 2 ^ j ∧ (ℓ % 5 = 2 ∨ ℓ % 5 = 3) := by
  by_cases char5 : ℓ = 5
  · subst ℓ
    rw [show j - 2 = j - 3 + 1 by omega, fiveFixed] at hit
    exact False.elim ((show (2 : ZMod 5) ≠ 0 by decide) hit)
  apply withGolden hp (by omega) char5
  intro A _ f inj a root branches
  have neg : (-1 : A) ≠ 1 := by
    let : Fact (2 < ℓ) := ⟨odd⟩
    intro h
    apply ZMod.neg_one_ne_one (n := ℓ)
    apply inj
    rw [map_neg, map_one, h]
  have zero : series A (j - 2) = 0 := by rw [← mapSeries f, hit, map_zero]
  have test := (goldenTest root (j - 2)).mp zero
  rw [Nat.sub_add_cancel (show 2 ≤ j by omega)] at test
  have ord := exactOrder neg test
  rw [Nat.pow_succ] at ord
  rcases branches with ⟨fixed, _⟩ | ⟨flip, sign⟩
  · have unit : a * (a - 1) = 1 := by linear_combination root
    have low : a ^ (ℓ - 1) = 1 := by
      calc
        _ = a ^ (ℓ - 1) * (a * (a - 1)) := by rw [unit, mul_one]
        _ = a ^ ℓ * (a - 1) := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos]
        _ = 1 := by rw [fixed, unit]
    have le := orderOf_le_of_pow_eq_one (show 0 < ℓ - 1 by omega) low
    omega
  · have hi : a ^ ((ℓ + 1) * 2) = 1 := by
      rw [pow_mul, negativeUnit root flip, neg_sq, one_pow]
    have le := orderOf_le_of_pow_eq_one (show 0 < (ℓ + 1) * 2 by omega) hi
    exact ⟨by omega, sign⟩

theorem smallResidue (j r m : ℕ) (hm : 1 < m) (unit : 2 ^ r % m = 1) :
    2 ^ j % m = 2 ^ (j % r) % m := by
  calc
    _ = 2 ^ (j % r + r * (j / r)) % m := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ r), unit,
        Nat.one_pow, Nat.mod_eq_of_lt hm, Nat.mul_one, Nat.mod_mod]

theorem forward {p j : ℕ} (big : 3 ≤ j) (shape : p + 1 = 2 ^ j)
    (hit : series (ZMod p) (j - 2) = 0) : p.Prime ∧ j % 4 = 3 := by
  have hi : 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) big
  obtain ⟨ℓ, hp, div⟩ := Nat.exists_prime_and_dvd (show p ≠ 1 by omega)
  have heven := Nat.two_pow_mod_two_eq_zero.mpr (show 0 < j by omega)
  have odd : 2 < ℓ := by
    have ge := hp.two_le
    by_contra hn
    have h2 : 2 ∣ p := by rwa [show 2 = ℓ by omega]
    have := Nat.mod_eq_zero_of_dvd h2
    omega
  have le := Nat.le_of_dvd (show 0 < p by omega) div
  let f := ZMod.castHom div (ZMod ℓ)
  have z : series (ZMod ℓ) (j - 2) = 0 := by rw [← mapSeries f, hit, map_zero]
  have hl := localOrder big hp odd (by omega) z
  have equal : ℓ = p := by omega
  subst ℓ
  refine ⟨hp, ?_⟩
  have jo : j % 2 ≠ 0 := by
    intro he
    have h3 := smallResidue j 2 3 (by decide) (by decide)
    rw [he, show (2 : ℕ) ^ 0 % 3 = 1 by decide] at h3
    have d : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have t := (Nat.dvd_prime hp).mp d
    omega
  by_contra bad
  have h5 := smallResidue j 4 5 (by decide) (by decide)
  rw [show j % 4 = 1 by omega, show (2 : ℕ) ^ 1 % 5 = 2 by decide] at h5
  omega

theorem backward {p j : ℕ} (big : 3 ≤ j) (shape : p + 1 = 2 ^ j)
    (hp : p.Prime) (residue : j % 4 = 3) : series (ZMod p) (j - 2) = 0 := by
  have hi : 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) big
  have h5 := smallResidue j 4 5 (by decide) (by decide)
  rw [residue, show (2 : ℕ) ^ 3 % 5 = 3 by decide] at h5
  have rem : p % 5 = 2 := by omega
  apply withGolden hp (by omega) (by omega)
  intro A _ f inj a root branches
  apply inj
  rw [mapSeries, map_zero, goldenTest root, Nat.sub_add_cancel (show 2 ≤ j by omega),
    ← shape]
  rcases branches with ⟨_, bad⟩ | ⟨flip, _⟩
  · omega
  · exact negativeUnit root flip

theorem auxiliary_iff {j : ℕ} (big : 3 ≤ j) :
    series (ZMod (2 ^ j - 1)) (j - 2) = 0 ↔
      Nat.Prime (2 ^ j - 1) ∧ j % 4 = 3 := by
  have shape : 2 ^ j - 1 + 1 = 2 ^ j := Nat.sub_add_cancel (Nat.two_pow_pos j)
  exact ⟨forward big shape, fun h => backward big shape h.1 h.2⟩

/-- Exact adapter for a trace with the one and doubling equations. -/
theorem trace_iff {j : ℕ} (big : 3 ≤ j) (T : ℕ → ZMod (2 ^ j - 1))
    (base : T 1 = 3) (twice : ∀ i, T (i * 2) = T i ^ 2 - 2) :
    T (2 ^ j / 4) = 0 ↔ Nat.Prime (2 ^ j - 1) ∧ j % 4 = 3 := by
  have q : 2 ^ j / 4 = 2 ^ (j - 2) := by
    have e : 2 ^ j = 2 ^ (j - 2) * 4 := by
      calc
        _ = 2 ^ (j - 2 + 2) := by rw [Nat.sub_add_cancel (show 2 ≤ j by omega)]
        _ = _ := Nat.pow_add _ _ _
    rw [e, Nat.mul_div_cancel _ (by decide : 0 < 4)]
  rw [q, atPower T base twice, auxiliary_iff big]

end BitRace.EF.MersenneThree

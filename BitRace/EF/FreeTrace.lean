import BitRace.EF.MersenneThree

/-!
# Independent trace on the exact plus-one cofactor family

Write P = 2^j. Only the shape n+1 = P(P−1)(P+1) is allowed.
An arbitrary field x is tested by j−2 trace doublings; it need not
have been supplied by any particular generator. Neither P−1 nor j
is assumed prime. No claim about computing x or about time bounds.

The rank-two quotient need not be a domain. We use a faithful map on
coefficients and a product annihilator, not cancellation of a factor.
-/

namespace BitRace.EF.FreeTrace

variable {R S : Type} [CommRing R] [CommRing S]

/-- D_{2^k}(x), with input x rather than a fixed start. -/
def ladder (x : R) : ℕ → R
  | 0 => x
  | k + 1 => ladder x k ^ 2 - 2

theorem transfer (f : R →+* S) (x : R) (k : ℕ) :
    f (ladder x k) = ladder (f x) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ladder, ladder, map_sub, map_pow, map_ofNat, ih]

theorem paired {a v : R} (unit : a * v = 1) (k : ℕ) :
    ladder (a + v) k = a ^ (2 ^ k) + v ^ (2 ^ k) := by
  induction k with
  | zero => rw [ladder, Nat.pow_zero, pow_one, pow_one]
  | succ k ih =>
    have h : a ^ (2 ^ k) * v ^ (2 ^ k) = 1 := by rw [← mul_pow, unit, one_pow]
    rw [ladder, ih, Nat.pow_succ, pow_mul, pow_mul]
    linear_combination 2 * h

section Quadratic

open Polynomial

/-- Coefficient injectivity is needed even if the discriminant vanishes. -/
theorem withPair {B : Type} [CommRing B] [Nontrivial B] (x : B) {goal : Prop}
    (supply : ∀ (A : Type) [CommRing A] (f : B →+* A), Function.Injective f →
      ∀ a v : A, a * v = 1 → a + v = f x → goal) : goal := by
  let p : Polynomial B := X ^ 2 - C x * X + 1
  have bound : p.natDegree ≤ 2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [p, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
    rw [ite_eq_right (show i ≠ 2 by omega), ite_eq_right (show 1 ≠ i by omega),
      ite_eq_right (show i ≠ 0 by omega)]
    simp
  have top : p.coeff 2 = 1 := by
    simp only [p, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
    simp
  have mon : p.Monic := monic_of_natDegree_le_of_coeff_eq_one 2 bound top
  have hd : p.natDegree = 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero bound (by rw [top]; exact one_ne_zero)
  let q := Ideal.Quotient.mk (Ideal.span {p})
  let f := q.comp (C : B →+* Polynomial B)
  refine supply _ f ?_ (q X) (f x - q X) ?_ ?_
  · intro y z eq
    by_contra ne
    have zero : Ideal.Quotient.mk (Ideal.span {p}) (C (y - z)) = 0 := by
      change f (y - z) = 0
      rw [map_sub, eq, sub_self]
    have le := mon.natDegree_le_of_dvd (C_ne_zero.mpr (sub_ne_zero.mpr ne))
      ((Ideal.Quotient.eq_zero_iff_dvd _ _).mp zero)
    rw [hd, natDegree_C] at le
    omega
  · have zero : q p = 0 := Ideal.Quotient.mk_singleton_self p
    have h : q X ^ 2 - f x * q X + 1 = 0 := by
      change q X ^ 2 - q (C x) * q X + 1 = 0
      simpa only [p, map_add, map_sub, map_pow, map_mul, map_one] using zero
    linear_combination -h
  · ring

end Quadratic

theorem fixed {ℓ : ℕ} (hp : ℓ.Prime) (f : ZMod ℓ →+* R) (x : ZMod ℓ) :
    (f x) ^ ℓ = f x := by
  let : NeZero ℓ := ⟨hp.ne_zero⟩
  have h (m : ℕ) : (f (m : ZMod ℓ)) ^ ℓ = f (m : ZMod ℓ) := by
    induction m with
    | zero => rw [Nat.cast_zero, map_zero, zero_pow hp.ne_zero]
    | succ m ih =>
      rw [Nat.cast_succ, map_add, map_one, MersenneThree.frobSum hp f, ih, one_pow]
  simpa only [ZMod.natCast_zmod_val] using h x.val

/-- If the full dyadic order is missing, some multiple lands at minus one. -/
theorem flip {a : R} {k u : ℕ} (hit : a ^ (2 ^ k) = -1)
    (miss : ¬ 2 ^ (k + 1) ∣ u) : ∃ t : ℕ, (a ^ u) ^ t = -1 := by
  induction k generalizing a u with
  | zero =>
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    rw [Nat.pow_zero, pow_one] at hit
    exact ⟨1, by rw [pow_one, hit, odd.neg_one_pow]⟩
  | succ k ih =>
    by_cases h : 2 ∣ u
    · obtain ⟨w, rfl⟩ := h
      rw [pow_mul a 2 w]
      apply ih
      · rw [← pow_mul, ← Nat.pow_succ']
        exact hit
      · intro d
        apply miss
        rw [Nat.pow_succ']
        exact Nat.mul_dvd_mul_left 2 d
    · have odd : Odd u := Nat.odd_iff.mpr (by omega)
      exact ⟨2 ^ (k + 1), by rw [← pow_mul, Nat.mul_comm, pow_mul, hit, odd.neg_one_pow]⟩

theorem extendZero {a v : R} (h : (a - 1) * (v - 1) = 0) (k : ℕ) :
    (a ^ k - 1) * (v - 1) = 0 := by
  induction k with
  | zero => rw [pow_zero, sub_self, zero_mul]
  | succ k ih =>
    rw [pow_succ]
    linear_combination a * ih + h

/-- The two differences may be zero divisors. If both indices miss P,
raising both coordinates makes the vanishing product equal four. -/
theorem signs {ℓ k : ℕ} (hp : ℓ.Prime) (odd : 2 < ℓ)
    (x : ZMod ℓ) (hit : ladder x k = 0) :
    2 ^ (k + 2) ∣ ℓ - 1 ∨ 2 ^ (k + 2) ∣ ℓ + 1 := by
  let : Fact (1 < ℓ) := ⟨hp.one_lt⟩
  apply withPair x
  intro A _ f inj a v unit sum
  have zero : a ^ (2 ^ k) + v ^ (2 ^ k) = 0 := by
    rw [← paired unit, sum, ← transfer, hit, map_zero]
  have unitPow (e : ℕ) : a ^ e * v ^ e = 1 := by rw [← mul_pow, unit, one_pow]
  have half : a ^ (2 ^ (k + 1)) = -1 := by
    rw [Nat.pow_succ, pow_mul]
    linear_combination a ^ (2 ^ k) * zero - unitPow (2 ^ k)
  have stable : a ^ ℓ + v ^ ℓ = a + v := by
    rw [← MersenneThree.frobSum hp f, sum, fixed hp f]
  have down : a ^ (ℓ - 1) = a ^ ℓ * v := by
    calc
      _ = a ^ (ℓ - 1) * (a * v) := by rw [unit, mul_one]
      _ = _ := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos]
  have both : (a ^ (ℓ - 1) - 1) * (a ^ (ℓ + 1) - 1) = 0 := by
    rw [down, pow_succ a ℓ]
    linear_combination a ^ ℓ * stable - unitPow ℓ + (a ^ ℓ) ^ 2 * unit
  by_contra bad
  obtain ⟨i, hi⟩ := flip (u := ℓ - 1) half (fun h => bad (Or.inl h))
  obtain ⟨t, ht⟩ := flip (u := ℓ + 1) half (fun h => bad (Or.inr h))
  have lift := extendZero both i
  rw [mul_comm] at lift
  have four := extendZero lift t
  rw [hi, ht] at four
  have null : f ((4 : ℕ) : ZMod ℓ) = 0 := by
    rw [map_natCast, Nat.cast_ofNat]
    linear_combination four
  have d : ℓ ∣ 4 := (ZMod.natCast_eq_zero_iff 4 ℓ).mp (inj (null.trans (map_zero f).symm))
  have small := Nat.le_of_dvd (show 0 < 2 by decide) (hp.dvd_of_dvd_pow
    (show ℓ ∣ 2 ^ 2 from d))
  omega

theorem oddDivisor {u j : ℕ} (d : u ∣ 2 ^ j) (odd : ¬ 2 ∣ u) : u = 1 := by
  obtain ⟨k, _, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  cases k with
  | zero => exact eq.trans (Nat.pow_zero 2)
  | succ k =>
    apply False.elim
    apply odd
    rw [eq, Nat.pow_succ']
    exact Nat.dvd_mul_right _ _

/-- Integer endpoint, no cancellation modulo a possibly composite input. -/
theorem noPair {P j r s : ℕ} (dyadic : P = 2 ^ j) (big : 8 ≤ P)
    (hr : 1 < r) (hs : 1 < s)
    (shape : r * s + 1 = P * (P - 1) * (P + 1))
    (dr : P ∣ r - 1) (ds : P ∣ s + 1) : False := by
  obtain ⟨u, eu⟩ := dr
  obtain ⟨v, ev⟩ := ds
  have er : P * u + 1 = r := by omega
  have hu : 0 < u := by
    by_contra bad
    rw [show u = 0 by omega, Nat.mul_zero] at eu
    omega
  have hv : 0 < v := by
    by_contra bad
    rw [show v = 0 by omega, Nat.mul_zero] at ev
    omega
  have sq : (P - 1) * (P + 1) + 1 = P * P := by
    obtain ⟨z, ez⟩ := Nat.exists_eq_add_of_le (show 1 ≤ P by omega)
    rw [ez, Nat.add_sub_cancel_left]
    ring
  have eq : P * (u * v) + v + 1 = P * P + u := by
    apply Nat.mul_left_cancel (show 0 < P by omega)
    calc
      _ = (P * u + 1) * (P * v) + P := by ring
      _ = r * (s + 1) + P := by rw [er, ← ev]
      _ = r * s + 1 + P + P * u := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ = P * ((P - 1) * (P + 1) + 1) + P * u := by rw [shape]; ring
      _ = _ := by rw [sq, Nat.mul_add]
  have north := Nat.le_mul_of_pos_left v hu
  have east := Nat.le_mul_of_pos_right u hv
  have prod : u * v = P := by
    rcases Nat.lt_trichotomy (u * v) P with lt | e | gt
    · have le := Nat.mul_le_mul_left P (show u * v + 1 ≤ P by omega)
      rw [Nat.mul_add, Nat.mul_one] at le
      omega
    · exact e
    · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show P + 1 ≤ u * v by omega)
      have ge := Nat.le_mul_of_pos_left w (show 0 < P by omega)
      have eq' : P * (u * v) = P * P + P + P * w := by rw [hw]; ring
      omega
  rw [prod] at eq
  by_cases even : 2 ∣ u
  · have dv : v ∣ 2 ^ j := by rw [← dyadic, ← prod]; exact Nat.dvd_mul_left _ _
    have one := oddDivisor dv (by omega)
    rw [one, Nat.mul_one] at prod
    omega
  · have du : u ∣ 2 ^ j := by rw [← dyadic, ← prod]; exact Nat.dvd_mul_right _ _
    have one := oddDivisor du even
    omega

/-- The verifier checks the shape and only a zero of the free-input ladder.
In particular x need not be a projection from any other certificate. -/
theorem independent {j n : ℕ} (big : 3 ≤ j)
    (shape : n + 1 = 2 ^ j * (2 ^ j - 1) * (2 ^ j + 1))
    (x : ZMod n) (hit : ladder x (j - 2) = 0) : n.Prime := by
  let P := 2 ^ j
  have size : 8 ≤ P := Nat.pow_le_pow_right (show 0 < 2 by decide) big
  change n + 1 = P * (P - 1) * (P + 1) at shape
  have total : P ∣ n + 1 := by
    rw [shape]
    exact dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
  have odd : 2 ∣ n + 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ j by omega)) total
  have positive : 1 < n := by
    have := Nat.le_of_dvd (Nat.succ_pos n) total
    omega
  obtain ⟨ℓ, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have large : 2 < ℓ := by
    have le := hp.two_le
    by_contra bad
    rw [show ℓ = 2 by omega] at hd
    omega
  let f := ZMod.castHom hd (ZMod ℓ)
  have branch := signs hp large (f x) (k := j - 2) (by rw [← transfer, hit, map_zero])
  rw [Nat.sub_add_cancel (show 2 ≤ j by omega)] at branch
  obtain ⟨m, eq⟩ := hd
  by_cases one : m = 1
  · rwa [eq, one, Nat.mul_one]
  have hm : 1 < m := by
    by_contra bad
    rw [show m = 0 by omega, Nat.mul_zero] at eq
    omega
  rw [eq] at total shape
  apply False.elim
  rcases branch with a | b
  · apply noPair (j := j) rfl size hp.one_lt hm shape a
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left a m)).mp
    rw [← Nat.add_assoc, ← Nat.add_one_mul, Nat.sub_add_cancel hp.pos]
    exact total
  · rw [Nat.mul_comm ℓ m] at shape
    refine noPair (j := j) rfl size hm hp.one_lt shape ?_ b
    apply (Nat.dvd_add_right total).mp
    rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel (show 1 ≤ m by omega),
      ← Nat.add_one_mul]
    exact dvd_mul_of_dvd_left b m

/-- In the broader odd-Q shape, 391 = 17 * 23 admits the false field 28.
It is excluded only by insisting on the stated input family. -/
theorem offShapeControl :
    391 + 1 = 8 * (8 - 1) * 7 ∧ ladder (28 : ZMod 391) 1 = 0 ∧
      ¬ Nat.Prime 391 := by
  refine ⟨by decide, ?_, ?_⟩
  · have z : (391 : ZMod 391) = 0 := by
      simpa only [Nat.cast_ofNat] using ZMod.natCast_self 391
    rw [ladder, ladder]
    linear_combination 2 * z
  · intro hp
    have := (Nat.dvd_prime hp).mp (show 17 ∣ 391 from ⟨23, rfl⟩)
    omega

end BitRace.EF.FreeTrace

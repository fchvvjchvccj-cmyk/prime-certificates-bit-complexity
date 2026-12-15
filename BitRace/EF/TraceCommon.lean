import BitRace.EF.TraceSeven

/-!
# A common sign from the fixed seven seed

A zero in either folded branch forces a common sign for three
and the specified dyadic part at every genuine prime factor.
The branch is allowed to depend on the factor. We only need
divisibility, not equality of the dyadic part of any order.
The trace, signed shape, two nonsquares and narrow integer window
remain hypotheses. No global time bound or coverage is asserted.
-/

namespace BitRace.EF.TraceCommon

open TraceMeet

variable {R : Type} [CommRing R]

/-- The auxiliary pair is formed at trace minus one, not at the seed.
This avoids division by three, by seven and by the discriminant. -/
theorem affine {z v x : R} (un : z * v = 1) (su : z + v = -1)
    (seed : 7 * x + 13 = 0) :
    ((3 * z - 5) * (x + 2)) * ((3 * v - 5) * (x + 2)) = 1 ∧
    (3 * z - 5) * (x + 2) + (3 * v - 5) * (x + 2) = x := by
  have inv : 7 * (x + 2) = 1 := by linear_combination seed
  have norm : (3 * z - 5) * (3 * v - 5) = 49 := by
    linear_combination 9 * un - 15 * su
  constructor
  · calc
      _ = ((3 * z - 5) * (3 * v - 5)) * (x + 2) ^ 2 := by ring
      _ = (7 * (x + 2)) ^ 2 := by rw [norm]; ring
      _ = 1 := by rw [inv, one_pow]
  · linear_combination 3 * (x + 2) * su - 2 * seed

theorem cube {z v : R} (un : z * v = 1) (su : z + v = -1) (p : ℕ) :
    (p % 3 = 1 → z ^ p = z) ∧ (p % 3 = 2 → z ^ p = v) := by
  have sq : z ^ 2 = v := by linear_combination (z - 1) * su - un
  have per : z ^ 3 = 1 := by rw [pow_succ, sq, mul_comm, un]
  have cut : z ^ (p % 3) = z ^ p := by
    calc
      _ = z ^ (p % 3 + 3 * (p / 3)) := by rw [pow_add, pow_mul, per, one_pow, mul_one]
      _ = z ^ p := by rw [Nat.mod_add_div]
  constructor
  · intro h
    rw [← cut, h, pow_one]
  · intro h
    rw [← cut, h, sq]

theorem frob {p : ℕ} (hp : p.Prime) (f : ZMod p →+* R) (x : ZMod p) (z : R) :
    ((3 * z - 5) * (f x + 2)) ^ p = (3 * z ^ p - 5) * (f x + 2) := by
  have h3 : (3 : R) ^ p = 3 := by
    simpa only [map_ofNat] using FreeTrace.fixed hp f 3
  have h5 : (-5 : R) ^ p = -5 := by
    simpa only [map_neg, map_ofNat] using FreeTrace.fixed hp f (-5)
  have hx : (f x + 2) ^ p = f x + 2 := by
    simpa only [map_add, map_ofNat] using FreeTrace.fixed hp f (x + 2)
  simp only [sub_eq_add_neg]
  rw [mul_pow, hx, MersenneThree.frobSum hp f, mul_pow, h3, h5]

/-- The period q can have additional even divisors. The multiplier e
is unrestricted: no division by its odd or even part takes place. -/
theorem dyadic {a : R} {k e q : ℕ} (neg : (-1 : R) ≠ 1)
    (half : a ^ (2 * (2 ^ k * e)) = -1) (back : a ^ q = 1) :
    2 ^ (k + 2) ∣ q := by
  have lift : (a ^ e) ^ (2 ^ (k + 1)) = -1 := by
    rw [← pow_mul, Nat.pow_succ, show e * (2 ^ k * 2) = 2 * (2 ^ k * e) by ring, half]
  by_contra miss
  obtain ⟨u, hu⟩ := FreeTrace.flip lift miss
  rw [← pow_mul a e q, Nat.mul_comm e q, pow_mul, back, one_pow, one_pow] at hu
  exact neg hu.symm

theorem combine {k r : ℕ} (tri : 3 ∣ r) (two : 2 ^ (k + 2) ∣ r) :
    3 * 2 ^ (k + 2) ∣ r :=
  (Nat.Coprime.pow_right (k + 2) (by decide : Nat.Coprime 3 2)).mul_dvd_of_dvd_of_dvd tri two

theorem atTwo (j : ℕ) : D (2 : R) j = 2 := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more i h0 h1 => rw [step, h0, h1]; ring

/-- A local zero supplies a signed divisor without computing a root.
The two Frobenius cases use the very same root and the very same sign. -/
theorem signedZero {p k e : ℕ} (hp : p.Prime) (large : 2 < p)
    (x : ZMod p) (seed : 7 * x + 13 = 0) (hit : D x (2 ^ k * e) = 0) :
    3 * 2 ^ (k + 2) ∣ p - 1 ∨ 3 * 2 ^ (k + 2) ∣ p + 1 := by
  by_cases char3 : p = 3
  · subst p
    have hx : x = 2 := by
      rw [show (7 : ZMod 3) = 1 by decide, show (13 : ZMod 3) = -2 by decide,
        one_mul] at seed
      linear_combination seed
    rw [hx, atTwo] at hit
    exact False.elim ((by decide : (2 : ZMod 3) ≠ 0) hit)
  have miss : p % 3 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  apply FreeTrace.withPair (-1 : ZMod p)
  intro S _ f inj z v un su
  rw [map_neg, map_one] at su
  have hf : 7 * f x + 13 = 0 := by
    simpa only [map_add, map_mul, map_ofNat, map_zero] using congrArg f seed
  let a := (3 * z - 5) * (f x + 2)
  let b := (3 * v - 5) * (f x + 2)
  have both : a * b = 1 ∧ a + b = f x := affine un su hf
  have hz : a ^ (2 ^ k * e) + b ^ (2 ^ k * e) = 0 := by
    rw [← pair f both.1 both.2, hit, map_zero]
  have unp : a ^ (2 ^ k * e) * b ^ (2 ^ k * e) = 1 := by
    rw [← mul_pow, both.1, one_pow]
  have half : a ^ (2 * (2 ^ k * e)) = -1 := by
    rw [Nat.mul_comm 2 (2 ^ k * e), pow_mul]
    linear_combination a ^ (2 ^ k * e) * hz - unp
  have neg : (-1 : S) ≠ 1 := by
    let : Fact (2 < p) := ⟨large⟩
    intro h
    apply ZMod.neg_one_ne_one (n := p)
    apply inj
    rw [map_neg, map_one, h]
  rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h
  · have fixed : a ^ p = a := by
      dsimp only [a]
      rw [frob hp f, (cube un su p).1 h]
    have back : a ^ (p - 1) = 1 := by
      calc
        _ = a ^ (p - 1) * (a * b) := by rw [both.1, mul_one]
        _ = a ^ p * b := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos]
        _ = 1 := by rw [fixed, both.1]
    exact Or.inl (combine (by omega) (dyadic neg half back))
  · have swap : a ^ p = b := by
      dsimp only [a, b]
      rw [frob hp f, (cube un su p).2 h]
    have back : a ^ (p + 1) = 1 := by rw [pow_succ, swap, mul_comm, both.1]
    exact Or.inr (combine (by omega) (dyadic neg half back))

/-- The folded zero can select different branches on different factors.
Cancellation is only used modulo a prime. -/
theorem eachFactor {n k d : ℕ} (big : 1 < n) (take : 2 ^ (k + 2) ∣ n + 1)
    (T : ZMod n) (seed : 7 * T + 13 = 0)
    (paid : D T (2 ^ k * (d + 2 + d)) + D T (2 ^ k * 2) = 0)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ n) :
    3 * 2 ^ (k + 2) ∣ p - 1 ∨ 3 * 2 ^ (k + 2) ∣ p + 1 := by
  let : Fact (1 < n) := ⟨big⟩
  have four : 4 ∣ n + 1 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ k + 2 by omega)) take
  have large : 2 < p := by
    have := hp.two_le
    by_contra h
    have even : 2 ∣ n := (show p = 2 by omega) ▸ hd
    omega
  let f := ZMod.castHom hd (ZMod p)
  have hf : 7 * f T + 13 = 0 := by
    simpa only [map_add, map_mul, map_ofNat, map_zero] using congrArg f seed
  have prod : D (f T) (2 ^ k * d) * D (f T) (2 ^ k * (d + 2)) = 0 := by
    rw [← TraceCouple.transport f, ← TraceCouple.transport f, ← map_mul,
      TraceSeven.scaled, paid, map_zero]
  by_cases second : D (f T) (2 ^ k * (d + 2)) = 0
  · exact signedZero hp large (f T) hf second
  · exact signedZero hp large (f T) hf (TraceSeven.localZero hp prod second)

/-- The sign constraint is multiplicative with multiplicity. Only the
residue modulo twelve is needed to recover the missing factor three. -/
theorem signs12 {n : ℕ} (pos : 0 < n)
    (all : ∀ p : ℕ, p.Prime → p ∣ n → p % 12 = 1 ∨ p % 12 = 11) :
    n % 12 = 1 ∨ n % 12 = 11 := by
  induction n using Nat.strongRecOn with | ind n ih
  by_cases one : n = 1
  · rw [one]
    decide
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd one
  have tail := ih (n / p) (Nat.div_lt_self pos hp.one_lt)
    (Nat.div_pos (Nat.le_of_dvd pos hd) hp.pos)
    (fun r pr dr => all r pr (Nat.dvd_trans dr (Nat.div_dvd_of_dvd hd)))
  have mult : p * (n / p) % 12 = 1 ∨ p * (n / p) % 12 = 11 := by
    rw [Nat.mul_mod]
    rcases all p hp hd with a | a <;> rcases tail with b | b <;> rw [a, b] <;> decide
  rwa [Nat.mul_div_cancel' hd] at mult

theorem total {n k : ℕ} (big : 1 < n) (take : 2 ^ (k + 2) ∣ n + 1)
    (all : ∀ p : ℕ, p.Prime → p ∣ n →
      3 * 2 ^ (k + 2) ∣ p - 1 ∨ 3 * 2 ^ (k + 2) ∣ p + 1) :
    3 * 2 ^ (k + 2) ∣ n + 1 := by
  have small : 4 ∣ 2 ^ (k + 2) := Nat.pow_dvd_pow 2 (show 2 ≤ k + 2 by omega)
  have mul : 12 ∣ 3 * 2 ^ (k + 2) := Nat.mul_dvd_mul_left 3 small
  have four := Nat.dvd_trans small take
  have ok : n % 12 = 1 ∨ n % 12 = 11 := by
    apply signs12 (by omega)
    intro p hp hd
    have := hp.two_le
    rcases all p hp hd with h | h
    · have := Nat.dvd_trans mul h
      omega
    · have := Nat.dvd_trans mul h
      omega
  exact combine (by omega) take

/-- The same signed M=2 window. No divisor floors, seed search, or
common drop are hypotheses here. The folded trajectory still costs. -/
theorem certify {n k d : ℕ} (big : 1 < n) (take : 2 ^ (k + 2) ∣ n + 1)
    (cap : n < 3 * (3 * 2 ^ (k + 2) - 1) ^ 2)
    (first : ∀ i : ℕ, n + 1 ≠ i ^ 2) (second : ∀ i : ℕ, 8 * (n + 1) + 1 ≠ i ^ 2)
    (T : ZMod n) (seed : 7 * T + 13 = 0)
    (paid : D T (2 ^ k * (d + 2 + d)) + D T (2 ^ k * 2) = 0) : n.Prime := by
  have all := eachFactor big take T seed paid
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have four : 4 ∣ 2 ^ (k + 2) := Nat.pow_dvd_pow 2 (show 2 ≤ k + 2 by omega)
  have av : 4 ≤ 2 ^ (k + 2) := Nat.le_of_dvd (Nat.pow_pos (by decide : 0 < 2)) four
  exact window (H := 3 * 2 ^ (k + 2)) (by omega) cap first second big hp hd le_rfl
    (total big take all) (all p hp hd)

end BitRace.EF.TraceCommon

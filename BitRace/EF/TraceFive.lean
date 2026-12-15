import BitRace.EF.MersenneThree

/-!
# A necessary streaming residue for the fixed trace 3

Odd prime factors, including all multiplicities, are handled locally.
The converse requires primality. A failed predicate merely rules out
the fixed trace equality; it is not a certificate of compositeness.
This is the arithmetic layer only.
-/

namespace BitRace.EF.TraceFive

open BitRace.EF.MersenneThree

variable {R S : Type} [CommRing R] [CommRing S]

/-- The entire interface needed for D_i(3). -/
structure Spec (T : ℕ → R) : Prop where
  start : T 0 = 2
  first : T 1 = 3
  step : ∀ i, T (i + 2) = 3 * T (i + 1) - T i

variable {T : ℕ → R}

theorem transfer (s : Spec T) (f : R →+* S) : Spec (fun i => f (T i)) := by
  constructor
  · rw [s.start, map_ofNat]
  · rw [s.first, map_ofNat]
  · intro i
    rw [s.step, map_sub, map_mul, map_ofNat]

theorem pair (s : Spec T) {x y : R} (hu : x * y = 1) (hs : x + y = 3)
    (k : ℕ) : T k = x ^ k + y ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [s.start, pow_zero, pow_zero, one_add_one_eq_two]
  | one => rw [s.first, pow_one, pow_one, hs]
  | more k h0 h1 =>
    rw [s.step, h1, h0, ← hs, pow_succ x (k + 1), pow_succ y (k + 1),
      pow_succ x k, pow_succ y k]
    linear_combination (x ^ k + y ^ k) * hu

theorem test (s : Spec T) {a : R} (root : a ^ 2 = a + 1) (k : ℕ) :
    T k = 0 ↔ a ^ (4 * k) = -1 := by
  have unit : a * (a - 1) = 1 := by linear_combination root
  have base : a ^ 2 + (a - 1) ^ 2 = 3 := by linear_combination 2 * root
  have u : a ^ 2 * (a - 1) ^ 2 = 1 := by rw [← mul_pow, unit, one_pow]
  have e : a ^ (4 * k) = ((a ^ 2) ^ k) ^ 2 := by
    rw [← pow_mul, ← pow_mul, show 2 * (k * 2) = 4 * k by omega]
  rw [pair s u base, e]
  let x := (a ^ 2) ^ k
  let y := ((a - 1) ^ 2) ^ k
  have h : x * y = 1 := by
    dsimp only [x, y]
    rw [← mul_pow, u, one_pow]
  change x + y = 0 ↔ x ^ 2 = -1
  constructor
  · intro z
    linear_combination x * z - h
  · intro z
    linear_combination y * z - x * h

/-- The double exponent 2m can return to one only when 4 divides m. -/
theorem four {a : R} {k m : ℕ} (neg : (-1 : R) ≠ 1)
    (hit : a ^ (4 * k) = -1) (back : a ^ (2 * m) = 1) : 4 ∣ m := by
  have even : 2 ∣ m := by
    by_contra h
    have odd : Odd m := Nat.odd_iff.mpr (by omega)
    have z : a ^ (4 * k * m) = 1 := by
      rw [show 4 * k * m = 2 * m * (2 * k) by ring, pow_mul, back, one_pow]
    rw [pow_mul, hit, odd.neg_one_pow] at z
    exact neg z
  obtain ⟨r, eq⟩ := even
  by_contra h
  have odd : Odd r := Nat.odd_iff.mpr (by omega)
  have z : a ^ (4 * k * r) = 1 := by
    rw [show 4 * k * r = 2 * m * k by rw [eq]; ring, pow_mul, back, one_pow]
  rw [pow_mul, hit, odd.neg_one_pow] at z
  exact neg z

/-- Residue subgroup {1,9,3,7} modulo 20. -/
def Good (n : ℕ) : Prop :=
  (n % 4 = 1 ∧ (n % 5 = 1 ∨ n % 5 = 4)) ∨
  (n % 4 = 3 ∧ (n % 5 = 2 ∨ n % 5 = 3))

theorem localGood {ℓ k : ℕ} (hp : ℓ.Prime) (odd : 2 < ℓ)
    {U : ℕ → ZMod ℓ} (s : Spec U) (hit : U k = 0) : Good ℓ := by
  by_cases char5 : ℓ = 5
  · subst ℓ
    have z := (test s (a := 3) (by decide) k).mp hit
    rw [pow_mul, show (3 : ZMod 5) ^ 4 = 1 by decide, one_pow] at z
    exact False.elim ((show (1 : ZMod 5) ≠ -1 by decide) z)
  apply withGolden hp (by omega) char5
  intro A _ f inj a root branches
  have neg : (-1 : A) ≠ 1 := by
    let : Fact (2 < ℓ) := ⟨odd⟩
    intro h
    apply ZMod.neg_one_ne_one (n := ℓ)
    apply inj
    rw [map_neg, map_one, h]
  have zero : f (U k) = 0 := by rw [hit, map_zero]
  have z := (test (transfer s f) root k).mp zero
  rcases branches with ⟨fixed, residues⟩ | ⟨flip, residues⟩
  · have unit : a * (a - 1) = 1 := by linear_combination root
    have low : a ^ (ℓ - 1) = 1 := by
      calc
        _ = a ^ (ℓ - 1) * (a * (a - 1)) := by rw [unit, mul_one]
        _ = a ^ ℓ * (a - 1) := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos]
        _ = 1 := by rw [fixed, unit]
    have h : a ^ (2 * (ℓ - 1)) = 1 := by rw [Nat.mul_comm, pow_mul, low, one_pow]
    have d := four neg z h
    exact Or.inl ⟨by omega, residues⟩
  · have h : a ^ (2 * (ℓ + 1)) = 1 := by
      rw [Nat.mul_comm, pow_mul, negativeUnit root flip, neg_sq, one_pow]
    have d := four neg z h
    exact Or.inr ⟨by omega, residues⟩

theorem goodMul {u v : ℕ} (hu : Good u) (hv : Good v) : Good (u * v) := by
  unfold Good at *
  rw [Nat.mul_mod u v 4, Nat.mul_mod u v 5]
  rcases hu with ⟨a, b | b⟩ | ⟨a, b | b⟩
  all_goals rcases hv with ⟨c, d | d⟩ | ⟨c, d | d⟩
  all_goals
    rw [a, b, c, d]
    decide

/-- Do not discard multiplicity: recurse through an actual quotient. -/
theorem product {m : ℕ} (pos : 0 < m)
    (support : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → Good ℓ) : Good m := by
  induction m using Nat.strongRecOn with | ind m ih
  by_cases one : m = 1
  · rw [one]
    unfold Good
    decide
  obtain ⟨ℓ, hp, hd⟩ := Nat.exists_prime_and_dvd one
  have tail := ih (m / ℓ) (Nat.div_lt_self pos hp.one_lt)
    (Nat.div_pos (Nat.le_of_dvd pos hd) hp.pos)
    (fun r pr dr => support r pr (Nat.dvd_trans dr (Nat.div_dvd_of_dvd hd)))
  have all := goodMul (support ℓ hp hd) tail
  rwa [Nat.mul_div_cancel' hd] at all

/-- No primality or square-free hypothesis. Every odd modulus with a zero
of the fixed trace has a compatible residue. -/
theorem necessary {n k : ℕ} (odd : n % 2 = 1) {U : ℕ → ZMod n}
    (s : Spec U) (hit : U k = 0) : Good n := by
  apply product (by omega)
  intro ℓ hp hd
  have large : 2 < ℓ := by
    have ge := hp.two_le
    by_contra hn
    have h2 : 2 ∣ n := by rwa [show 2 = ℓ by omega]
    have := Nat.mod_eq_zero_of_dvd h2
    omega
  let f := ZMod.castHom hd (ZMod ℓ)
  exact localGood hp large (transfer s f) (k := k) (by rw [hit, map_zero])

theorem primary {n : ℕ} (shape : n % 4 = 3) {U : ℕ → ZMod n}
    (s : Spec U) (hit : U ((n + 1) / 4) = 0) :
    n % 5 = 2 ∨ n % 5 = 3 := by
  have h := necessary (by omega) s hit
  unfold Good at h
  omega

/-- Positive residues suffice for the top trace ONLY under actual primality.
This does not discharge the other trace or its nonzero condition. -/
theorem primaryPrime {n : ℕ} (hp : n.Prime) (shape : n % 4 = 3)
    {U : ℕ → ZMod n} (s : Spec U) :
    U ((n + 1) / 4) = 0 ↔ n % 5 = 2 ∨ n % 5 = 3 := by
  refine ⟨primary shape s, ?_⟩
  intro res
  apply withGolden hp (by omega) (by omega)
  intro A _ f inj a root branches
  apply inj
  rw [map_zero]
  apply (test (transfer s f) root ((n + 1) / 4)).mpr
  rw [show 4 * ((n + 1) / 4) = n + 1 by omega]
  rcases branches with ⟨_, bad⟩ | ⟨flip, _⟩
  · omega
  · exact negativeUnit root flip

theorem quotientResidue {j n Q : ℕ} (width : j % 4 = 3)
    (shape : n + 1 = 2 ^ j * (2 ^ j - 1) * Q) :
    (n % 5 = 2 ∨ n % 5 = 3) ↔ (Q % 5 = 3 ∨ Q % 5 = 4) := by
  have h := smallResidue j 4 5 (by decide) (by decide)
  rw [width, show (2 : ℕ) ^ 3 % 5 = 3 by decide] at h
  have p : (2 ^ j - 1) % 5 = 2 := by
    have advance : ∀ m : ℕ, (m + 1) % 5 = 3 → m % 5 = 2 := by
      intro m eq
      omega
    apply advance
    rwa [Nat.sub_add_cancel (Nat.two_pow_pos j)]
  have a : 2 ^ j * (2 ^ j - 1) % 5 = 1 := by
    rw [Nat.mul_mod, h, p]
  have b : (n + 1) % 5 = Q % 5 := by
    rw [shape, Nat.mul_mod, a, Nat.one_mul, Nat.mod_mod]
  omega

/-- Both input-side equalities force the streaming shape even for composite n.
Never infer the two equalities from this inexpensive flag. -/
theorem dualFilter {j n Q : ℕ} (big : 3 ≤ j)
    (shape : n + 1 = 2 ^ j * (2 ^ j - 1) * Q)
    {U : ℕ → ZMod n} (s : Spec U) (hit : U ((n + 1) / 4) = 0)
    (aux : series (ZMod (2 ^ j - 1)) (j - 2) = 0) :
    j % 4 = 3 ∧ (Q % 5 = 3 ∨ Q % 5 = 4) := by
  have width := ((auxiliary_iff big).mp aux).2
  have h : 4 ∣ n + 1 := by
    rw [shape]
    have d : 4 ∣ 2 ^ j := Nat.pow_dvd_pow 2 (show 2 ≤ j by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _
  have := Nat.mod_eq_zero_of_dvd h
  exact ⟨width, (quotientResidue width shape).mp (primary (by omega) s hit)⟩

end BitRace.EF.TraceFive

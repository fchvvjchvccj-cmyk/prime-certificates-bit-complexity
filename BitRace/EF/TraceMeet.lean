import BitRace.EF.FreeTrace
import BitRace.EF.JointSupport

/-!
# One common factor from two adjacent odd trace drops

The high trace at m*l*(l+2) is a required verifier input equality.
The two short reads at 2*m and 2*m*(l+1) must come from that very
same T. No factor, order, local root or timing guarantee is supplied.
In particular the last conditional window test is not a generator.
-/

namespace BitRace.EF.TraceMeet

section Trace

variable {R S : Type} [CommRing R] [CommRing S]

def row (x : R) : ℕ → R × R
  | 0 => (2, x)
  | i + 1 =>
    let t := row x i
    (t.2, x * t.2 - t.1)

def D (x : R) (i : ℕ) : R := (row x i).1

theorem step (x : R) (k : ℕ) : D x (k + 2) = x * D x (k + 1) - D x k := rfl

theorem pair (f : R →+* S) {a v : S} {x : R} (unit : a * v = 1)
    (sum : a + v = f x) (k : ℕ) : f (D x k) = a ^ k + v ^ k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [show D x 0 = 2 by rfl, map_ofNat, pow_zero, pow_zero, one_add_one_eq_two]
  | one => rw [show D x 1 = x by rfl, pow_one, pow_one, sum]
  | more k h0 h1 =>
    rw [step, map_sub, map_mul, h1, h0, ← sum, pow_succ a (k + 1),
      pow_succ v (k + 1), pow_succ a k, pow_succ v k]
    linear_combination (a ^ k + v ^ k) * unit

theorem compose [Nontrivial R] (x : R) (m k : ℕ) :
    D (D x m) k = D x (m * k) := by
  apply FreeTrace.withPair x
  intro S _ f inj a v unit sum
  have both : a ^ m * v ^ m = 1 := by rw [← mul_pow, unit, one_pow]
  apply inj
  rw [pair f both (pair f unit sum m).symm k, pair f unit sum, pow_mul, pow_mul]

theorem projection [Nontrivial R] (x : R) (l : ℕ) :
    D x l * D x (l + 2) = D x (l + 2 + l) + D x 2 := by
  apply FreeTrace.withPair x
  intro S _ f inj a v unit sum
  have both : a ^ l * v ^ l = 1 := by rw [← mul_pow, unit, one_pow]
  apply inj
  rw [map_mul, map_add, pair f unit sum l, pair f unit sum (l + 2),
    pair f unit sum (l + 2 + l), pair f unit sum 2,
    pow_add a (l + 2), pow_add v (l + 2), pow_add a l 2, pow_add v l 2]
  linear_combination (a ^ 2 + v ^ 2) * both

/-- Coefficients at zero; no inverse of x or cancellation is used. -/
theorem oddPart (x : R) (j : ℕ) :
    ∃ u v : R, D x (2 * j) = (-1 : R) ^ j * 2 + x * u ∧
      D x (2 * j + 1) = x * ((-1 : R) ^ j * (2 * (j : R) + 1) + x * v) := by
  induction j with
  | zero =>
    refine ⟨0, 0, ?_, ?_⟩
    · rw [Nat.mul_zero, show D x 0 = 2 by rfl]
      ring
    · rw [Nat.mul_zero, show D x (0 + 1) = x by rfl, Nat.cast_zero]
      ring
  | succ j ih =>
    obtain ⟨u, v, he, ho⟩ := ih
    let w := D x (2 * j + 1) - u
    have ev : D x (2 * (j + 1)) = (-1 : R) ^ (j + 1) * 2 + x * w := by
      rw [Nat.mul_succ, step, he, pow_succ]
      dsimp only [w]
      ring
    have nx : D x (2 * (j + 1) + 1) = x * D x (2 * (j + 1)) - D x (2 * j + 1) := by
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, step, Nat.mul_succ]
    refine ⟨w, w - v, ev, ?_⟩
    rw [nx, ev, ho, Nat.cast_succ, pow_succ]
    ring

end Trace

/-- The same prime kills every multiplier killing c, even for a prime power modulus. -/
theorem support {n : ℕ} (big : 1 < n) {c : ZMod n} (ne : c ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ∃ hd : p ∣ n,
      ∀ z : ZMod n, c * z = 0 → ZMod.castHom hd (ZMod p) z = 0 := by
  let : NeZero n := ⟨by omega⟩
  have test : ¬ n ∣ c.val := by
    intro bad
    exact ne ((ZMod.natCast_zmod_val c).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr bad))
  obtain ⟨p, hp, hd, prime, kill⟩ := JointSupport.annihilator (by omega : 0 < n) test
  refine ⟨p, Nat.prime_def.mpr ⟨hp, prime⟩, hd, ?_⟩
  intro z hz
  have d : n ∣ c.val * z.val := by
    apply (ZMod.natCast_eq_zero_iff _ n).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hz]
  have zp : (z.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr (kill _ d)
  rw [← ZMod.natCast_zmod_val z, map_natCast, zp]

theorem avoid {n p e : ℕ} (hp : 1 < p) (hd : p ∣ n)
    (take : e ∣ n + 1) (odd : Odd e) {x y c : ZMod n}
    (eq : c = x * y) (top : D x e = 0)
    (kill : ∀ z : ZMod n, c * z = 0 → ZMod.castHom hd (ZMod p) z = 0) :
    ZMod.castHom hd (ZMod p) x ≠ 0 := by
  intro bad
  obtain ⟨j, rfl⟩ := odd
  obtain ⟨_, v, _, h⟩ := oddPart x j
  rw [h] at top
  have z := kill ((-1 : ZMod n) ^ j * (2 * (j : ZMod n) + 1) + x * v)
    (by rw [eq, mul_right_comm, top, zero_mul])
  rw [map_add, map_mul, map_pow, map_neg, map_one, map_add, map_mul,
    map_ofNat, map_natCast, map_one, map_mul, bad, zero_mul, add_zero] at z
  have unit : (-1 : ZMod p) ^ j * (-1 : ZMod p) ^ j = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have pd : p ∣ 2 * j + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    calc
      _ = ((-1 : ZMod p) ^ j * (-1 : ZMod p) ^ j) * (2 * (j : ZMod p) + 1) := by rw [unit, one_mul]
      _ = _ := by rw [mul_assoc, z, mul_zero]
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) hp
    ((Nat.dvd_add_right hd).mp (Nat.dvd_trans pd take))

/-- l = s−1, l+2 = s+1. The common support witnesses both local nonzeros. -/
theorem oneFactor {n l m : ℕ} (big : 1 < n) (odd : Odd l)
    (take : l * (l + 2) ∣ n + 1) (T : ZMod n)
    (paid : D T (m * (l * (l + 2))) = 0)
    (linked : D T (m * (l + 2 + l)) + D T (m * 2) ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ∃ hd : p ∣ n,
      ZMod.castHom hd (ZMod p) (D T (m * l)) ≠ 0 ∧
      ZMod.castHom hd (ZMod p) (D T (m * (l + 2))) ≠ 0 := by
  let : Fact (1 < n) := ⟨big⟩
  have prod : D T (m * l) * D T (m * (l + 2)) =
      D T (m * (l + 2 + l)) + D T (m * 2) := by
    simpa only [compose] using projection (D T m) l
  obtain ⟨p, hp, hd, kill⟩ := support big linked
  refine ⟨p, hp, hd, ?_, ?_⟩
  · refine avoid (e := l + 2) hp.one_lt hd (Nat.dvd_trans (Nat.dvd_mul_left _ _) take)
      (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd; omega)) prod.symm ?_ kill
    rw [compose, Nat.mul_assoc, paid]
  · refine avoid (e := l) hp.one_lt hd (Nat.dvd_trans (Nat.dvd_mul_right _ _) take)
      odd (prod.symm.trans (mul_comm _ _)) ?_ kill
    rw [compose, Nat.mul_assoc, Nat.mul_comm (l + 2) l, paid]

/-- Conditional integer window. Both small products are tested, including both signs. -/
theorem noPair {n H E r s : ℕ} (low : 1 < H) (cap : n < 3 * (H - 1) ^ 2)
    (first : ∀ k : ℕ, n + 1 ≠ k ^ 2) (second : ∀ k : ℕ, 8 * (n + 1) + 1 ≠ k ^ 2)
    (large : H ≤ E) (hr : 1 < r) (hs : 1 < s)
    (shape : n = r * s) (up : E ∣ r - 1) (down : E ∣ s + 1) : False := by
  obtain ⟨u, eu⟩ := up
  obtain ⟨v, ev⟩ := down
  have er : r = E * u + 1 := by omega
  have hu : 1 ≤ u := by
    by_contra bad
    rw [show u = 0 by omega, Nat.mul_zero] at eu
    omega
  have hv : 1 ≤ v := by
    by_contra bad
    rw [show v = 0 by omega, Nat.mul_zero] at ev
    omega
  have ru : (H - 1) * u ≤ r := by
    have := Nat.mul_le_mul_right u (show H - 1 ≤ E by omega)
    omega
  have sv : (H - 1) * v ≤ s := by
    have le := Nat.mul_le_mul_right v large
    have eq : (H - 1) * v + v = H * v := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (show 1 ≤ H by omega)]
    omega
  have tiny : u * v < 3 := by
    by_contra bad
    have wrong : 3 * (H - 1) ^ 2 ≤ n := by
      calc
        _ ≤ (u * v) * (H - 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = (H - 1) * u * ((H - 1) * v) := by ring
        _ ≤ n := by rw [shape]; exact Nat.mul_le_mul ru sv
    omega
  have opt : (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
    have lu := Nat.le_mul_of_pos_right u hv
    have lv := Nat.le_mul_of_pos_left v hu
    by_cases uu : u = 1
    · omega
    by_cases vv : v = 1
    · omega
    have := Nat.mul_le_mul (by omega : 2 ≤ u) (by omega : 2 ≤ v)
    omega
  have eq : n + 1 + E * u = E ^ 2 * (u * v) + E * v := by
    calc
      _ = (E * u + 1) * (s + 1) := by rw [shape, er]; ring
      _ = _ := by rw [ev]; ring
  rcases opt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply first E
    ring_nf at eq ⊢
    omega
  · apply second (4 * E + 1)
    ring_nf at eq ⊢
    omega
  · obtain ⟨z, ez⟩ := Nat.exists_eq_add_of_le (show 1 ≤ E by omega)
    apply second (4 * z + 3)
    rw [ez] at eq
    ring_nf at eq ⊢
    omega

/-- The order and signed Frobenius conclusion must still be established
on this same factor. It is not an output of the two reads alone. -/
theorem window {n H E p : ℕ} (low : 1 < H) (cap : n < 3 * (H - 1) ^ 2)
    (first : ∀ k : ℕ, n + 1 ≠ k ^ 2) (second : ∀ k : ℕ, 8 * (n + 1) + 1 ≠ k ^ 2)
    (big : 1 < n) (hp : p.Prime) (hd : p ∣ n)
    (large : H ≤ E) (total : E ∣ n + 1)
    (sign : E ∣ p - 1 ∨ E ∣ p + 1) : n.Prime := by
  obtain ⟨m, eq⟩ := hd
  by_cases one : m = 1
  · rwa [eq, one, Nat.mul_one]
  have hm : 1 < m := by
    by_contra bad
    rw [show m = 0 by omega, Nat.mul_zero] at eq
    omega
  rw [eq] at total
  apply False.elim
  rcases sign with a | b
  · refine noPair low cap first second large hp.one_lt hm eq a ?_
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left a m)).mp
    rw [← Nat.add_assoc, ← Nat.add_one_mul, Nat.sub_add_cancel hp.pos]
    exact total
  · refine noPair low cap first second large hm hp.one_lt (eq.trans (Nat.mul_comm p m)) ?_ b
    apply (Nat.dvd_add_right total).mp
    rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel (show 1 ≤ m by omega),
      ← Nat.add_one_mul]
    exact dvd_mul_of_dvd_left b m

end BitRace.EF.TraceMeet

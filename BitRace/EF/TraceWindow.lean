import BitRace.EF.FreeTrace
import BitRace.EF.TraceFive

/-!
# A quantitative cofactor window for a single independent trace

Write P = 2^j, n+1 = P(P−1)Q. Restrict to j ≡ 3 (mod 4),
Q ≡ 3,4 (mod 5), 2Q ≤ 3(P+1). No primality condition on P−1
and no parity condition on Q. An arbitrary field x suffices if
j−2 trace doublings end at zero. On primes we construct such an x
from the trace at three. Computing that projection is NOT free.
This file is an arithmetic equivalence, not a machine time bound.
-/

namespace BitRace.EF.TraceWindow

open BitRace.EF.FreeTrace

/-- The non-strict window bound suffices because u is strictly positive. -/
theorem carry {P Q u v : ℕ} (pos : 0 < P)
    (hu : 0 < u) (hv : 0 < v) (window : 2 * Q ≤ 3 * (P + 1))
    (eq : P * (u * v) + v + Q = P * Q + u) :
    ∃ k, (k = 1 ∨ k = 2) ∧ Q = u * v + k ∧ v + Q = P * k + u := by
  have east := Nat.le_mul_of_pos_right u hv
  have north := Nat.le_mul_of_pos_left v hu
  have lt : u * v < Q := by
    by_contra bad
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show Q ≤ u * v by omega)
    have ge := Nat.le_mul_of_pos_left w pos
    have ex : P * (u * v) = P * Q + P * w := by rw [hw, Nat.mul_add]
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le lt.le
  have sk : v + Q = P * k + u := by
    have e : P * Q = P * (u * v) + P * k := by rw [hk, Nat.mul_add]
    omega
  refine ⟨k, ?_, hk, sk⟩
  by_contra bad
  have ge := Nat.mul_le_mul_left P (show 3 ≤ k by omega)
  omega

/-- Five possible low digits of u. All four allowed pairs of Q,k fail. -/
theorem lowDigits {u v Q k : ℕ} (small : k = 1 ∨ k = 2)
    (res : Q % 5 = 3 ∨ Q % 5 = 4)
    (area : ((u % 5 * (v % 5)) % 5 + k % 5) % 5 = Q % 5)
    (side : (v % 5 + Q % 5) % 5 = ((3 * (k % 5)) % 5 + u % 5) % 5) :
    False := by
  have casesU : u % 5 = 0 ∨ u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
  rcases casesU with h | h | h | h | h
  all_goals
    rw [h] at area side
    omega

theorem noPair {P Q r s : ℕ} (big : 8 ≤ P) (width : P % 5 = 3)
    (res : Q % 5 = 3 ∨ Q % 5 = 4) (window : 2 * Q ≤ 3 * (P + 1))
    (hr : 1 < r) (hs : 1 < s) (shape : r * s + 1 = P * (P - 1) * Q)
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
  have high : r * s + 1 + P * Q = P * (P * Q) := by
    calc
      _ = P * (P - 1 + 1) * Q := by rw [shape]; ring
      _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ P by omega), Nat.mul_assoc]
  have eq : P * (u * v) + v + Q = P * Q + u := by
    apply Nat.mul_left_cancel (show 0 < P by omega)
    calc
      _ = (P * u + 1) * (P * v) + P * Q := by ring
      _ = r * (s + 1) + P * Q := by rw [er, ← ev]
      _ = r * s + 1 + P * Q + P * u := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ = _ := by rw [high, Nat.mul_add]
  obtain ⟨k, small, area, side⟩ := carry (by omega) hu hv window eq
  apply lowDigits (u := u) (v := v) small res
  · rw [← Nat.mul_mod, ← Nat.add_mod, ← area]
  · rw [← width, ← Nat.mul_mod, ← Nat.add_mod, ← Nat.add_mod, side]

/-- The verifier checks the shape and only a zero of the free-input ladder.
In particular x need not be a projection from any other certificate. -/
theorem independent {j n Q : ℕ} (width : j % 4 = 3)
    (res : Q % 5 = 3 ∨ Q % 5 = 4) (window : 2 * Q ≤ 3 * (2 ^ j + 1))
    (shape : n + 1 = 2 ^ j * (2 ^ j - 1) * Q)
    (x : ZMod n) (hit : ladder x (j - 2) = 0) : n.Prime := by
  have big : 3 ≤ j := by omega
  let P := 2 ^ j
  have h := MersenneThree.smallResidue j 4 5 (by decide) (by decide)
  rw [width, show (2 : ℕ) ^ 3 % 5 = 3 by decide] at h
  have size : 8 ≤ P := Nat.pow_le_pow_right (show 0 < 2 by decide) big
  change n + 1 = P * (P - 1) * Q at shape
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
  · apply noPair size h res window hp.one_lt hm shape a
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left a m)).mp
    rw [← Nat.add_assoc, ← Nat.add_one_mul, Nat.sub_add_cancel hp.pos]
    exact total
  · rw [Nat.mul_comm ℓ m] at shape
    refine noPair size h res window hm hp.one_lt shape ?_ b
    apply (Nat.dvd_add_right total).mp
    rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel (show 1 ≤ m by omega),
      ← Nat.add_one_mul]
    exact dvd_mul_of_dvd_left b m

/-- Adjacent terms of the ordinary unscaled trace at three. -/
def adjacent (R : Type) [CommRing R] : ℕ → R × R
  | 0 => (2, 3)
  | k + 1 =>
    let t := adjacent R k
    (t.2, 3 * t.2 - t.1)

def three (R : Type) [CommRing R] (k : ℕ) : R := (adjacent R k).1

theorem threeSpec (R : Type) [CommRing R] : TraceFive.Spec (three R) :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- Exact arithmetic composition, not a bound on finding the projection. -/
theorem project (R : Type) [CommRing R] [Nontrivial R] (C k : ℕ) :
    ladder (three R C) k = three R (C * 2 ^ k) := by
  apply withPair (3 : R)
  intro A _ f inj a b hab hs
  have sum : a + b = 3 := by rw [hs, map_ofNat]
  have terms (i : ℕ) : f (three R i) = a ^ i + b ^ i :=
    TraceFive.pair (TraceFive.transfer (threeSpec R) f) hab sum i
  have unit : a ^ C * b ^ C = 1 := by rw [← mul_pow, hab, one_pow]
  apply inj
  rw [transfer, terms C, terms (C * 2 ^ k), paired unit, pow_mul, pow_mul]

/-- A particular witness on every prime in the residue family. The window
is only required for the reverse implication, where x is untrusted. -/
theorem honest {j n Q : ℕ} (width : j % 4 = 3) (res : Q % 5 = 3 ∨ Q % 5 = 4)
    (shape : n + 1 = 2 ^ j * (2 ^ j - 1) * Q) (hp : n.Prime) :
    ladder (three (ZMod n) ((2 ^ j - 1) * Q)) (j - 2) = 0 := by
  let : Fact (1 < n) := ⟨hp.one_lt⟩
  have big : 2 ≤ j := by omega
  have div : 4 ∣ n + 1 := by
    rw [shape]
    have d : 4 ∣ 2 ^ j := Nat.pow_dvd_pow 2 big
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _
  have := Nat.mod_eq_zero_of_dvd div
  have hit := (TraceFive.primaryPrime hp (by omega) (threeSpec (ZMod n))).mpr
    ((TraceFive.quotientResidue width shape).mpr res)
  have pw : 2 ^ (j - 2) * 4 = 2 ^ j := by
    rw [show 4 = (2 : ℕ) ^ 2 by decide, ← Nat.pow_add, Nat.sub_add_cancel big]
  have index : (n + 1) / 4 = (2 ^ j - 1) * Q * 2 ^ (j - 2) := by
    have eq : n + 1 = (2 ^ j - 1) * Q * 2 ^ (j - 2) * 4 := by
      rw [Nat.mul_assoc _ _ 4, pw, shape]
      ring
    rw [eq, Nat.mul_div_cancel _ (by decide : 0 < 4)]
  rw [project, ← index]
  exact hit

/-- A short independent residue is equivalent to primality on the guarded
window, without an auxiliary primality assumption on the Mersenne factor. -/
theorem iff_window {j n Q : ℕ} (width : j % 4 = 3)
    (res : Q % 5 = 3 ∨ Q % 5 = 4) (window : 2 * Q ≤ 3 * (2 ^ j + 1))
    (shape : n + 1 = 2 ^ j * (2 ^ j - 1) * Q) :
    n.Prime ↔ ∃ x : ZMod n, ladder x (j - 2) = 0 := by
  constructor
  · intro hp
    exact ⟨_, honest width res shape hp⟩
  · rintro ⟨x, hit⟩
    exact independent width res window shape x hit

end BitRace.EF.TraceWindow

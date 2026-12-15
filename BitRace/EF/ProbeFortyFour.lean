import BitRace.EF.FreeTrace
import Mathlib.Tactic.Linarith

/-!
# A signed window and the fixed trace four, without an auxiliary prime

Here P = 2^j with j even and at least 10. The input shape is exactly
n + 1 = P (3P + 1) (3P + 89). A zero at the independent field is
sufficient. A prime in this shape also supplies the specific field
obtained from the trace at four. Neither 3P + 1 nor 3P + 89 is assumed
prime. This is not a statement about machine clocks or general inputs.
-/

namespace BitRace.EF.ProbeFortyFour

open BitRace.EF.FreeTrace

section Window

variable {k P u v z : ℤ}

def delta (P k : ℤ) : ℤ := (89 + k * P) ^ 2 + 4 * (9 * P + 270 - k)

def residual (k : ℤ) : ℤ := 4 * k ^ 2 * (270 - k) - 3204 * k - 324

theorem adjacent {w D : ℤ} (hw : 0 ≤ w)
    (lower : w ^ 2 < D) (upper : D < (w + 1) ^ 2) (eq : z ^ 2 = D) : False := by
  have gap (x : ℤ) (pos : 0 ≤ x) (e : x ^ 2 = D) : False := by
    rcases le_or_gt x w with le | gt
    · have h := mul_self_le_mul_self pos le
      linarith only [e, h, lower]
    · have h := mul_self_le_mul_self (show 0 ≤ w + 1 by omega) (show w + 1 ≤ x by omega)
      linarith only [e, h, upper]
  rcases le_total (0 : ℤ) z with a | a
  · exact gap z a eq
  · exact gap (-z) (by omega) (by rw [neg_sq, eq])

/-- Lower end of the adjacent square bracket for the exceptional j = 10. -/
def edgeRoot (k : ℤ) : ℤ :=
  if k = -9 then 9129 else
  if k = -8 then 8105 else
  if k = -7 then 7081 else
  if k = -6 then 6058 else
  if k = -5 then 5034 else
  if k = -4 then 4011 else
  if k = -3 then 2989 else
  if k = -2 then 1968 else
  if k = -1 then 955 else
  if k = 0 then 214 else
  if k = 1 then 1129 else
  if k = 2 then 2145 else
  if k = 3 then 3166 else
  if k = 4 then 4189 else
  if k = 5 then 5212 else
  if k = 6 then 6236 else
  if k = 7 then 7259 else
  if k = 8 then 8283 else 9307

theorem carryTable (lo : -9 ≤ k) (hi : k ≤ 9) :
    0 ≤ edgeRoot k ∧ (edgeRoot k) ^ 2 < delta 1024 k ∧
    delta 1024 k < (edgeRoot k + 1) ^ 2 ∧
    (k = 0 ∨ (1 ≤ k ^ 2 ∧ -(k ^ 2) ≤ k ∧ residual k ≠ 0 ∧
      -4000 * k ^ 2 ≤ residual k ∧ residual k ≤ 4000 * k ^ 2)) := by
  have all : k = -9 ∨
      k = -8 ∨
      k = -7 ∨
      k = -6 ∨
      k = -5 ∨
      k = -4 ∨
      k = -3 ∨
      k = -2 ∨
      k = -1 ∨
      k = 0 ∨
      k = 1 ∨
      k = 2 ∨
      k = 3 ∨
      k = 4 ∨
      k = 5 ∨
      k = 6 ∨
      k = 7 ∨
      k = 8 ∨
      k = 9 := by omega
  rcases all with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst k <;> decide

/-- Lifting by k removes the fractional center of the nonzero windows. -/
theorem offCenter (large : 4096 ≤ P) (lo : -9 ≤ k) (hi : k ≤ 9)
    (nz : k ≠ 0) (eq : z ^ 2 = delta P k) : False := by
  obtain ⟨one, side, nonzero, low, high⟩ := (carryTable lo hi).2.2.2.resolve_left nz
  let s := k * (k * P + 89) + 18
  have center : 4007 * k ^ 2 + 18 ≤ s := by
    have h := mul_le_mul_of_nonneg_left large (sq_nonneg k)
    dsimp only [s]
    linarith only [h, side]
  have exactSq : (k * z) ^ 2 = s ^ 2 + residual k := by
    rw [mul_pow, eq]
    dsimp only [s, residual, delta]
    ring
  rcases lt_or_gt_of_ne nonzero with neg | pos
  · refine adjacent (w := s - 1) (by omega) ?_ ?_ exactSq
    · linarith only [center, one, low]
    · rw [sub_add_cancel]
      linarith only [neg]
  · refine adjacent (w := s) (by omega) (by linarith only [pos]) ?_ exactSq
    linarith only [center, one, high]

theorem centerLarge {a : ℕ} (large : 10 ≤ a)
    (eq : z ^ 2 = delta ((2 : ℤ) ^ (a + a)) 0) : False := by
  have h : (1024 : ℤ) ≤ 2 ^ a :=
    pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) large
  rw [delta, pow_add] at eq
  refine adjacent (w := 6 * 2 ^ a) (by omega) ?_ ?_ eq
  · linarith only [h]
  · linarith only [h]

theorem centerEdge {a : ℕ} (low : 5 ≤ a) (high : a < 10)
    (eq : z ^ 2 = delta ((2 : ℤ) ^ (a + a)) 0) : False := by
  have casesA : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
  rcases casesA with h | h | h | h | h <;> subst a
  · exact adjacent (w := 214) (by decide) (by decide) (by decide) eq
  · exact adjacent (w := 395) (by decide) (by decide) (by decide) eq
  · exact adjacent (w := 773) (by decide) (by decide) (by decide) eq
  · exact adjacent (w := 1538) (by decide) (by decide) (by decide) eq
  · exact adjacent (w := 3073) (by decide) (by decide) (by decide) eq

theorem excludeDelta {a : ℕ} (large : 5 ≤ a) (lo : -9 ≤ k) (hi : k ≤ 9)
    (eq : z ^ 2 = delta ((2 : ℤ) ^ (a + a)) k) : False := by
  by_cases atEdge : a = 5
  · subst a
    obtain ⟨h, l, u, _⟩ := carryTable lo hi
    exact adjacent h l u eq
  by_cases zero : k = 0
  · subst k
    rcases le_or_gt 10 a with b | b
    · exact centerLarge b eq
    · exact centerEdge large b eq
  have bound : (4096 : ℤ) ≤ 2 ^ (a + a) :=
    pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) (show 12 ≤ a + a by omega)
  exact offCenter bound lo hi zero eq

theorem window (size : 1024 ≤ P) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (eq : P * (u * v) + v = (3 * P + 1) * (3 * P + 89) + u) :
    ∃ c : ℤ, -9 ≤ c ∧ c ≤ 9 ∧ (u + v) ^ 2 = delta P c := by
  let c := 9 * P + 270 - u * v
  have side : v - u = 89 + c * P := by
    dsimp only [c]
    linear_combination eq
  have area : u * v = 9 * P + 270 - c := by dsimp only [c]; ring
  refine ⟨c, ?_, ?_, ?_⟩
  · by_contra h
    have cross := mul_le_mul_of_nonneg_right (show c ≤ -10 by omega)
      (show 0 ≤ P - 1 by omega)
    have ea := mul_le_mul_of_nonneg_left hv (show 0 ≤ u by omega)
    linarith only [cross, ea, side, area, size, hv]
  · by_contra h
    have cross := mul_le_mul_of_nonneg_right (show 10 ≤ c by omega)
      (show 0 ≤ P by omega)
    have eb := mul_le_mul_of_nonneg_right hu (show 0 ≤ v by omega)
    linarith only [cross, eb, side, area, hu, size, h]
  · rw [delta, ← side, ← area]
    ring

end Window

/-- The split uses one actual prime and its entire cofactor. -/
theorem noPair {a P r s : ℕ} (pw : P = 2 ^ (a + a)) (big : 5 ≤ a)
    (hr : 1 < r) (hs : 1 < s)
    (shape : r * s + 1 = P * (3 * P + 1) * (3 * P + 89))
    (dr : P ∣ r - 1) (ds : P ∣ s + 1) : False := by
  have size : 1024 ≤ P := by
    rw [pw]
    exact Nat.pow_le_pow_right (show 0 < 2 by decide) (show 10 ≤ a + a by omega)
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
  have eq : P * (u * v) + v = (3 * P + 1) * (3 * P + 89) + u := by
    apply Nat.mul_left_cancel (show 0 < P by omega)
    calc
      _ = (P * u + 1) * (P * v) := by ring
      _ = r * (s + 1) := by rw [er, ← ev]
      _ = r * s + 1 + P * u := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ = _ := by rw [shape]; ring
  have intEq : (P : ℤ) * (u * (v : ℤ)) + v =
      (3 * (P : ℤ) + 1) * (3 * (P : ℤ) + 89) + u := by exact_mod_cast eq
  obtain ⟨k, lo, hi, gap⟩ := window (by omega) (by omega) (by omega) intEq
  have ip : (P : ℤ) = 2 ^ (a + a) := by exact_mod_cast pw
  rw [ip] at gap
  exact excludeDelta big lo hi gap

theorem independent {j n : ℕ} (big : 10 ≤ j) (even : j % 2 = 0)
    (shape : n + 1 = 2 ^ j * (3 * 2 ^ j + 1) * (3 * 2 ^ j + 89))
    (x : ZMod n) (hit : ladder x (j - 2) = 0) : n.Prime := by
  let P := 2 ^ j
  have size : 1024 ≤ P := Nat.pow_le_pow_right (show 0 < 2 by decide) big
  change n + 1 = P * (3 * P + 1) * (3 * P + 89) at shape
  have pw : P = 2 ^ (j / 2 + j / 2) := congrArg (fun s : ℕ => 2 ^ s) (by omega : j = j / 2 + j / 2)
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
  · apply noPair (a := j / 2) pw (by omega) hp.one_lt hm shape a
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left a m)).mp
    rw [← Nat.add_assoc, ← Nat.add_one_mul, Nat.sub_add_cancel hp.pos]
    exact total
  · rw [Nat.mul_comm ℓ m] at shape
    refine noPair (a := j / 2) pw (by omega) hm hp.one_lt shape ?_ b
    apply (Nat.dvd_add_right total).mp
    rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel (show 1 ≤ m by omega),
      ← Nat.add_one_mul]
    exact dvd_mul_of_dvd_left b m

section Trace

variable {R S : Type} [CommRing R] [CommRing S]

def row (R : Type) [CommRing R] : ℕ → R × R
  | 0 => (2, 4)
  | i + 1 =>
    let t := row R i
    (t.2, 4 * t.2 - t.1)

def four (R : Type) [CommRing R] (i : ℕ) : R := (row R i).1

theorem pair (f : R →+* S) {a v : S} (unit : a * v = 1)
    (sum : a + v = 4) (k : ℕ) : f (four R k) = a ^ k + v ^ k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [show four R 0 = 2 by rfl, map_ofNat, pow_zero, pow_zero, one_add_one_eq_two]
  | one => rw [show four R 1 = 4 by rfl, map_ofNat, pow_one, pow_one, sum]
  | more k h0 h1 =>
    have step : four R (k + 2) = 4 * four R (k + 1) - four R k := rfl
    rw [step, map_sub, map_mul, map_ofNat, h1, h0, ← sum, pow_succ a (k + 1),
      pow_succ v (k + 1), pow_succ a k, pow_succ v k]
    linear_combination (a ^ k + v ^ k) * unit

theorem project [Nontrivial R] (C k : ℕ) :
    ladder (four R C) k = four R (C * 2 ^ k) := by
  apply withPair (4 : R)
  intro A _ f inj a b hab hs
  have sum : a + b = 4 := by rw [hs, map_ofNat]
  have unit : a ^ C * b ^ C = 1 := by rw [← mul_pow, hab, one_pow]
  apply inj
  rw [transfer, pair f hab sum C, pair f hab sum (C * 2 ^ k), paired unit,
    pow_mul, pow_mul]

theorem sixth {a v : R} (unit : a * v = 1) (sum : a + v = 1) : a ^ 6 = 1 := by
  have eq : a ^ 2 = a - 1 := by linear_combination a * sum - unit
  have h : a ^ 3 = -1 := by linear_combination (a + 1) * eq
  rw [show 6 = (3 : ℕ) * 2 by decide, pow_mul, h, neg_sq, one_pow]

theorem powerResidue {a : R} {k : ℕ} (h : a ^ k = 1) (n : ℕ) :
    a ^ n = a ^ (n % k) := by
  calc
    _ = a ^ (n % k + k * (n / k)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]

/-- A formal square root of three, made from a sixth and a fourth root.
Frobenius negates it, with no cancellation inside the extension ring. -/
theorem sqrtThree {n : ℕ} (hp : n.Prime) (cl : n % 24 = 7)
    (f : ZMod n →+* R) {a v i : R} (unit : a * v = 1)
    (sum : a + v = 1) (isq : i ^ 2 = -1) :
    ((a - v) * i) ^ 2 = 3 ∧ ((a - v) * i) ^ n = -((a - v) * i) := by
  have aF : a ^ n = a := by rw [powerResidue (sixth unit sum), show n % 6 = 1 by omega, pow_one]
  have vF : v ^ n = v := by
    rw [powerResidue (sixth ((mul_comm v a).trans unit) ((add_comm v a).trans sum)),
      show n % 6 = 1 by omega, pow_one]
  have i4 : i ^ 4 = 1 := by rw [show 4 = (2 : ℕ) * 2 by decide, pow_mul, isq, neg_sq, one_pow]
  have iF : i ^ n = -i := by
    rw [powerResidue i4, show n % 4 = 3 by omega, show 3 = (2 : ℕ) + 1 by decide,
      pow_succ, isq, neg_one_mul]
  have dif : (a - v) ^ 2 = -3 := by
    linear_combination (a + v + 1) * sum - 4 * unit
  have fix : (a - v) ^ n = a - v := by
    rw [sub_eq_add_neg, MersenneThree.frobSum hp f, (hp.odd_of_ne_two (by omega)).neg_pow, aF, vF]
  constructor
  · rw [mul_pow, dif, isq]
    ring
  · rw [mul_pow, fix, iF, mul_neg]

/-- Divide by two only on coefficients in the prime field, not in a quotient. -/
theorem fourZero {n : ℕ} (hp : n.Prime) (cl : n % 24 = 7)
    (f : ZMod n →+* R) (inj : Function.Injective f)
    {i y : R} (isq : i ^ 2 = -1) (ysq : y ^ 2 = 3) (fy : y ^ n = -y) :
    four (ZMod n) ((n + 1) / 4) = 0 := by
  let m := (n + 1) / 4
  have plus (v : R) : ((1 + v) ^ 2) ^ (m * 2) = (1 + v ^ n) * (1 + v) := by
    rw [← pow_mul, show 2 * (m * 2) = n + 1 by dsimp only [m]; omega,
      pow_succ, MersenneThree.frobSum hp f, one_pow]
  have i4 : i ^ 4 = 1 := by rw [show 4 = (2 : ℕ) * 2 by decide, pow_mul, isq, neg_sq, one_pow]
  have fi : i ^ n = -i := by
    rw [powerResidue i4, show n % 4 = 3 by omega, show 3 = (2 : ℕ) + 1 by decide,
      pow_succ, isq, neg_one_mul]
  have im : i ^ (m * 2) = 1 := by
    rw [powerResidue i4, show m * 2 % 4 = 0 by dsimp only [m]; omega, pow_zero]
  have two : (2 : R) ^ (m * 2) = 2 := by
    have h := plus i
    rw [show (1 + i) ^ 2 = 2 * i by linear_combination isq,
      mul_pow, im, mul_one, fi] at h
    linear_combination h - isq
  have neg : 2 * ((2 + y) ^ m) ^ 2 = -2 := by
    have h := plus y
    rw [show (1 + y) ^ 2 = 2 * (2 + y) by linear_combination ysq,
      mul_pow, two, pow_mul, fy] at h
    linear_combination h - ysq
  have unit : (2 + y) * (2 - y) = 1 := by linear_combination -ysq
  have hu : (2 + y) ^ m * (2 - y) ^ m = 1 := by rw [← mul_pow, unit, one_pow]
  have eq : f ((2 : ZMod n) * four (ZMod n) m) = f 0 := by
    rw [map_mul, map_ofNat, pair f unit (by ring), map_zero]
    linear_combination (2 - y) ^ m * neg - 2 * (2 + y) ^ m * hu
  have scalar : ((((n + 1) / 2 : ℕ) : ZMod n) * 2) = 1 := by
    have eqn : (n + 1) / 2 * 2 = n + 1 := by omega
    have castEq := congrArg (fun k : ℕ => (k : ZMod n)) eqn
    change (((n + 1) / 2 * 2 : ℕ) : ZMod n) = ((n + 1 : ℕ) : ZMod n) at castEq
    rw [Nat.cast_mul, Nat.cast_two, Nat.cast_succ, ZMod.natCast_self, zero_add] at castEq
    exact castEq
  calc
    _ = 1 * four (ZMod n) m := (one_mul _).symm
    _ = _ := by rw [← scalar, mul_assoc, inj eq, mul_zero]

theorem honest {n : ℕ} (hp : n.Prime) (cl : n % 24 = 7) :
    four (ZMod n) ((n + 1) / 4) = 0 := by
  let : Fact (1 < n) := ⟨hp.one_lt⟩
  apply withPair (1 : ZMod n)
  intro A _ f inj a v av sum
  let : Nontrivial A := ⟨⟨f 0, f 1, fun eq => zero_ne_one (inj eq)⟩⟩
  apply withPair (0 : A)
  intro B _ g injG i t it zero
  have sq : i ^ 2 = -1 := by
    rw [map_zero] at zero
    linear_combination i * zero - it
  have hsum : g a + g v = 1 := by rw [← map_add, sum, map_one, map_one]
  have hu : g a * g v = 1 := by rw [← map_mul, av, map_one]
  obtain ⟨hy, fy⟩ := sqrtThree hp cl (g.comp f) hu hsum sq
  exact fourZero hp cl (g.comp f) (injG.comp inj) sq hy fy

end Trace

/-- Check the input before using the fixed start. -/
theorem residue {j n : ℕ} (big : 10 ≤ j) (even : j % 2 = 0)
    (shape : n + 1 = 2 ^ j * (3 * 2 ^ j + 1) * (3 * 2 ^ j + 89)) : n % 24 = 7 := by
  have dv : 8 ∣ n + 1 := by
    rw [shape]
    have d : 8 ∣ 2 ^ j := Nat.pow_dvd_pow 2 (show 3 ≤ j by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _
  have rem := MersenneThree.smallResidue j 2 3 (by decide) (by decide)
  rw [even, show (2 : ℕ) ^ 0 % 3 = 1 by decide] at rem
  have r : (n + 1) % 3 = 2 := by
    rw [shape, Nat.mul_mod, Nat.mul_mod (2 ^ j) (3 * 2 ^ j + 1) 3, rem,
      show (3 * 2 ^ j + 1) % 3 = 1 by omega, show (3 * 2 ^ j + 89) % 3 = 2 by omega]
  omega

/-- Fixed trace test. Computing the projection is not free. -/
theorem criterion {j n : ℕ} (big : 10 ≤ j) (even : j % 2 = 0)
    (shape : n + 1 = 2 ^ j * (3 * 2 ^ j + 1) * (3 * 2 ^ j + 89)) :
    n.Prime ↔ four (ZMod n) ((n + 1) / 4) = 0 := by
  constructor
  · exact fun hp => honest hp (residue big even shape)
  · intro hit
    let P := 2 ^ j
    let C := (3 * P + 1) * (3 * P + 89)
    have size : 1024 ≤ P := Nat.pow_le_pow_right (show 0 < 2 by decide) big
    have total : P ∣ n + 1 := by
      rw [shape]
      exact dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
    have hn : 1 < n := by
      have := Nat.le_of_dvd (Nat.succ_pos n) total
      omega
    let : Fact (1 < n) := ⟨hn⟩
    have pw : 2 ^ (j - 2) * 4 = P := by
      rw [show 4 = (2 : ℕ) ^ 2 by decide, ← Nat.pow_add, Nat.sub_add_cancel (show 2 ≤ j by omega)]
    have ix : (n + 1) / 4 = C * 2 ^ (j - 2) := by
      have eq : n + 1 = C * 2 ^ (j - 2) * 4 := by
        rw [Nat.mul_assoc _ _ 4, pw]
        change n + 1 = P * (3 * P + 1) * (3 * P + 89) at shape
        dsimp only [C]
        rw [shape]
        ring
      rw [eq, Nat.mul_div_cancel _ (show 0 < 4 by decide)]
    apply independent big even shape (four (ZMod n) C)
    rw [project, ← ix]
    exact hit

end BitRace.EF.ProbeFortyFour

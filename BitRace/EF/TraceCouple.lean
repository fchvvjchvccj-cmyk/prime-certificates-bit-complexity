import BitRace.EF.TraceMeet

/-!
# Coupled odd-part lower bound without computing a primitive root

Use one paid trace and two projections of that very same trajectory.
The local sign, divisor and common support are all existential proof data.
The costs of testing large indices and of finding a successful T are not
bounded. Only the explicit M=2 window is covered.
-/

namespace BitRace.EF.TraceCouple

open TraceMeet

variable {R S : Type} [CommRing R] [CommRing S]

theorem transport (f : R →+* S) (T : R) (i : ℕ) :
    f (D T i) = D (f T) i := by
  induction i using Nat.twoStepInduction with
  | zero =>
    rw [show D T 0 = 2 by rfl, show D (f T) 0 = 2 by rfl, map_ofNat]
  | one => rfl
  | more k h0 h1 =>
    rw [step, map_sub, map_mul, h0, h1, step (f T) k]

theorem gcdPower (a : R) (i j : ℕ) :
    a ^ i = 1 → a ^ j = 1 → a ^ (Nat.gcd i j) = 1 := by
  induction i, j using Nat.gcd.induction with
  | H0 j =>
    intro _ hj
    rw [Nat.gcd_zero_left, hj]
  | H1 i j _ ih =>
    intro hi hj
    rw [Nat.gcd_rec]
    refine ih ?_ hi
    calc
      _ = a ^ (j % i + i * (j / i)) := by rw [pow_add, pow_mul, hi, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div, hj]

/-- The branch missing the two-part is invertible enough to kill the
other difference. No domain assumption on the quadratic extension. -/
theorem force {p k d i j : ℕ} (hp : p.Prime) (big : 2 < p)
    (f : ZMod p →+* R) {a : R}
    (half : (a ^ d) ^ (2 ^ (k + 1)) = -1)
    (bad : ¬ 2 ^ (k + 2) ∣ i)
    (both : (a ^ i - 1) * (a ^ j - 1) = 0) : a ^ j = 1 := by
  obtain ⟨u, hu⟩ := FreeTrace.flip half bad
  have flip : (a ^ i) ^ (d * u) = -1 := by
    rw [pow_mul, ← pow_mul a i d, Nat.mul_comm i d, pow_mul, hu]
  have killed := FreeTrace.extendZero both (d * u)
  rw [flip] at killed
  have pzero : (p : R) = 0 := by
    rw [← map_natCast f, (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl p), map_zero]
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨t, ht⟩ := (show 2 ∣ p + 1 by omega)
  have inv : (2 : R) * (t : R) = 1 := by
    calc
      _ = ((2 * t : ℕ) : R) := by rw [Nat.cast_mul, Nat.cast_ofNat]
      _ = _ := by rw [← ht, Nat.cast_add, Nat.cast_one, pzero, zero_add]
  linear_combination -(t : R) * killed - (a ^ j - 1) * inv

/-- A second power relation missing either odd block forces its projected
trace to be zero. This direction uses no extraction of a root order. -/
theorem vanish {a v : R} (unit : a * v = 1) {k l h g : ℕ} (odd : Odd h)
    (half : (a ^ (l * h)) ^ (2 ^ (k + 1)) = -1)
    (full : (a ^ (2 ^ (k + 2))) ^ g = 1) (dvd : g ∣ l) :
    a ^ (2 ^ k * l) + v ^ (2 ^ k * l) = 0 := by
  let x := a ^ (2 ^ k * l)
  let y := v ^ (2 ^ k * l)
  have cv : x * y = 1 := by
    dsimp only [x, y]
    rw [← mul_pow, unit, one_pow]
  have period : (a ^ (2 ^ (k + 2))) ^ l = 1 := by
    obtain ⟨w, hw⟩ := dvd
    rw [hw, pow_mul, full, one_pow]
  have sq : (x ^ 2) ^ 2 = 1 := by
    dsimp only [x]
    rw [← pow_mul a (2 ^ k * l) 2, ← pow_mul,
      show 2 ^ k * l * 2 * 2 = 2 ^ (k + 2) * l by rw [pow_add]; ring]
    exact (pow_mul _ _ _).trans period
  have hm : (x ^ 2) ^ h = -1 := by
    dsimp only [x]
    rw [← pow_mul a (2 ^ k * l) 2, ← pow_mul,
      show 2 ^ k * l * 2 * h = l * h * 2 ^ (k + 1) by rw [pow_succ]; ring]
    exact (pow_mul _ _ _).trans half
  obtain ⟨u, hu⟩ := odd
  rw [hu, pow_succ, pow_mul, sq, one_pow, one_mul] at hm
  change x + y = 0
  linear_combination y * hm - x * cv

/-- Divisor floors are checked separately for the two blocks. The gcd
split is exact, so the lower bounds multiply without double counting. -/
theorem floors {l h A B g : ℕ} (valid : g ∣ l * h) (hg : 0 < g)
    (dl : ¬ g ∣ l) (dh : ¬ g ∣ h)
    (left : ∀ u : ℕ, 1 < u → u ∣ l → A ≤ u)
    (right : ∀ u : ℕ, 1 < u → u ∣ h → B ≤ u) :
    A * B ≤ g := by
  let s := Nat.gcd g l
  have pos : 0 < s := Nat.gcd_pos_of_pos_left l hg
  have d1 : s ∣ g := Nat.gcd_dvd_left g l
  have d2 : s ∣ l := Nat.gcd_dvd_right g l
  have ie : s * (g / s) = g := Nat.mul_div_cancel' d1
  have dv : g / s ∣ h := by
    have co : Nat.Coprime (g / s) (l / s) := Nat.coprime_div_gcd_div_gcd pos
    apply co.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left pos).mp
    rw [ie, ← Nat.mul_assoc, Nat.mul_div_cancel' d2]
    exact valid
  have su : 1 < s := by
    by_contra bad
    rw [show s = 1 by omega, Nat.div_one] at dv
    exact dh dv
  have sv : 1 < g / s := by
    have := Nat.div_pos (Nat.le_of_dvd hg d1) pos
    by_contra bad
    rw [show g / s = 1 by omega, Nat.mul_one] at ie
    exact dl (ie ▸ d2)
  exact (Nat.mul_le_mul (left _ su d2) (right _ sv dv)).trans ie.le

/-- From the actual local traces to a large divisor of a single signed
index. E is a witness, not a supplied factor or an exact root order. -/
theorem bridge {p k l A B : ℕ} (hp : p.Prime) (large : 2 < p)
    (odd : Odd l) (x : ZMod p)
    (top : D x (2 ^ k * (l * (l + 2))) = 0)
    (nonzeroL : D x (2 ^ k * l) ≠ 0) (nonzeroR : D x (2 ^ k * (l + 2)) ≠ 0)
    (left : ∀ u : ℕ, 1 < u → u ∣ l → A ≤ u)
    (right : ∀ u : ℕ, 1 < u → u ∣ l + 2 → B ≤ u) :
    ∃ E : ℕ, 2 ^ (k + 2) * (A * B) ≤ E ∧ E ∣ 2 ^ (k + 2) * (l * (l + 2)) ∧
      (E ∣ p - 1 ∨ E ∣ p + 1) := by
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  let P := 2 ^ (k + 2)
  let d := l * (l + 2)
  have pos : 0 < d := by
    have := Nat.odd_iff.mp odd
    exact Nat.mul_pos (by omega) (by omega)
  apply FreeTrace.withPair x
  intro S _ f inj a v unit sum
  have ok (i : ℕ) : a ^ i * v ^ i = 1 := by rw [← mul_pow, unit, one_pow]
  have zero : a ^ (2 ^ k * d) + v ^ (2 ^ k * d) = 0 := by
    rw [← pair f unit sum, show D x (2 ^ k * d) = 0 from top, map_zero]
  have half : (a ^ d) ^ (2 ^ (k + 1)) = -1 := by
    rw [Nat.pow_succ, pow_mul, ← pow_mul a d (2 ^ k), Nat.mul_comm d (2 ^ k)]
    linear_combination a ^ (2 ^ k * d) * zero - ok (2 ^ k * d)
  have signed : P ∣ p - 1 ∨ P ∣ p + 1 := by
    apply FreeTrace.signs hp large (k := k) (D x d)
    apply inj
    rw [FreeTrace.transfer, pair f unit sum, FreeTrace.paired (ok d),
      ← pow_mul a d, ← pow_mul v d, Nat.mul_comm d (2 ^ k), zero, map_zero]
  have unique : P ∣ p - 1 → P ∣ p + 1 → False := by
    intro u w
    have four : 4 ∣ P := Nat.pow_dvd_pow 2 (show 2 ≤ k + 2 by omega)
    have up := Nat.dvd_trans four u
    have down := Nat.dvd_trans four w
    omega
  have stable : a ^ p + v ^ p = a + v := by
    rw [← MersenneThree.frobSum hp f, sum, FreeTrace.fixed hp f]
  have down : a ^ (p - 1) = a ^ p * v := by
    calc
      _ = a ^ (p - 1) * (a * v) := by rw [unit, mul_one]
      _ = _ := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos]
  have both : (a ^ (p - 1) - 1) * (a ^ (p + 1) - 1) = 0 := by
    rw [down, pow_succ a p]
    linear_combination a ^ p * stable - ok p + (a ^ p) ^ 2 * unit
  obtain ⟨q, hq, period, sign⟩ :
      ∃ q : ℕ, P ∣ q ∧ a ^ q = 1 ∧ (q = p - 1 ∨ q = p + 1) := by
    rcases signed with u | w
    · rw [mul_comm] at both
      exact ⟨p - 1, u, force hp large f half (unique u) both, Or.inl rfl⟩
    · exact ⟨p + 1, w, force hp large f half (fun h => unique h w) both, Or.inr rfl⟩
  obtain ⟨r, eq⟩ := hq
  have pd : (a ^ P) ^ d = 1 := by
    dsimp only [P]
    rw [← pow_mul, Nat.mul_comm (2 ^ (k + 2)) d, pow_mul, Nat.pow_succ 2 (k + 1),
      pow_mul, half, neg_sq, one_pow]
  have pr : (a ^ P) ^ r = 1 := by rw [← pow_mul, ← eq, period]
  let g := Nat.gcd r d
  have pg : (a ^ P) ^ g = 1 := gcdPower (a ^ P) r d pr pd
  have dl : ¬ g ∣ l := by
    intro h
    have plus : Odd (l + 2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd; omega)
    apply nonzeroL
    apply inj
    rw [pair f unit sum, map_zero]
    exact vanish unit plus half pg h
  have dh : ¬ g ∣ l + 2 := by
    intro h
    have flip : (a ^ ((l + 2) * l)) ^ (2 ^ (k + 1)) = -1 := by
      rw [Nat.mul_comm (l + 2) l]
      exact half
    apply nonzeroR
    apply inj
    rw [pair f unit sum, map_zero]
    exact vanish unit odd flip pg h
  have gd : g ∣ d := Nat.gcd_dvd_right r d
  have minG := floors gd (Nat.pos_of_dvd_of_pos gd pos) dl dh left right
  have take : P * g ∣ q := by
    rw [eq]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left r d)
  refine ⟨P * g, Nat.mul_le_mul_left _ minG, Nat.mul_dvd_mul_left _ gd, ?_⟩
  rcases sign with h | h
  · exact Or.inl (h ▸ take)
  · exact Or.inr (h ▸ take)

/-- Only the two lower bounds on nontrivial divisors, the shape and
window guards, and the same-input trace tests remain as hypotheses. -/
theorem certify {n k l A B : ℕ} (big : 1 < n) (odd : Odd l)
    (take : 2 ^ (k + 2) * (l * (l + 2)) ∣ n + 1)
    (left : ∀ u : ℕ, 1 < u → u ∣ l → A ≤ u)
    (right : ∀ u : ℕ, 1 < u → u ∣ l + 2 → B ≤ u)
    (low : 1 < 2 ^ (k + 2) * (A * B)) (cap : n < 3 * (2 ^ (k + 2) * (A * B) - 1) ^ 2)
    (first : ∀ j : ℕ, n + 1 ≠ j ^ 2) (second : ∀ j : ℕ, 8 * (n + 1) + 1 ≠ j ^ 2)
    (T : ZMod n) (paid : D T (2 ^ k * (l * (l + 2))) = 0)
    (linked : D T (2 ^ k * (l + 2 + l)) + D T (2 ^ k * 2) ≠ 0) : n.Prime := by
  have raw : l * (l + 2) ∣ n + 1 :=
    Nat.dvd_trans (Nat.dvd_mul_left _ _) take
  obtain ⟨p, hp, hd, dl, dh⟩ := oneFactor big odd raw T paid linked
  have even : 2 ∣ n + 1 := Nat.dvd_trans
    (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (show 1 ≤ k + 2 by omega)) _) take
  have large : 2 < p := by
    have := hp.two_le
    by_contra bad
    have two : 2 ∣ n := (show p = 2 by omega) ▸ hd
    omega
  let f := ZMod.castHom hd (ZMod p)
  obtain ⟨E, bound, dvd, sign⟩ := bridge hp large odd (k := k) (f T)
    (by rw [← transport, paid, map_zero]) (by rw [← transport]; exact dl)
    (by rw [← transport]; exact dh) left right
  exact window low cap first second big hp hd bound (Nat.dvd_trans dvd take) sign

end BitRace.EF.TraceCouple

import BitRace.EF.FreeTrace

/-!
# A shorter free dyadic trace in a cubic window

Write n + 1 = P f (B - 1), P = 2^a, B = 4^t, f in {1,5}.
One may test a completely untrusted X with h - 2 doublings if
A = 2^h divides P, 4 ≤ A and n + 1 ≤ A^3. Exclude B = 2P for f = 1.
The cofactor of a selected prime need not be prime or coprime to it.
This provides a sufficient condition only, not a generator or a clock.
-/

namespace BitRace.EF.FreeCubic

/-- A strict step between two powers of two costs a factor of two. -/
theorem doubleStep {i j : ℕ} (lt : i < j) : 2 ^ i * 2 ≤ 2 ^ j := by
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) lt

theorem squareEight (x : ℕ) :
    x * x % 8 = 0 ∨ x * x % 8 = 1 ∨ x * x % 8 = 4 := by
  rw [Nat.mul_mod]
  have residues : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases residues with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Multiplying an odd part congruent to three modulo four by a
power of two cannot make it a square. -/
theorem notSquare {w : ℕ} (bad : w % 4 = 3) (i x : ℕ) :
    2 ^ i * w ≠ x * x := by
  induction i using Nat.twoStepInduction generalizing x with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    have := squareEight x
    omega
  | one =>
    rw [Nat.pow_one]
    have := squareEight x
    omega
  | more i ih _ =>
    intro eq
    have even : 2 ∣ x * x := by
      rw [← eq]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 1 ≤ i + 2 by omega)) _
    have ex : 2 ∣ x := or_self_iff.mp (Nat.prime_two.dvd_mul.mp even)
    obtain ⟨y, hy⟩ := ex
    apply ih y
    apply Nat.mul_left_cancel (show 0 < 4 by decide)
    calc
      _ = 2 ^ (i + 2) * w := by rw [Nat.pow_add]; ring
      _ = x * x := eq
      _ = _ := by rw [hy]; ring

theorem tailMod {t f : ℕ} (ht : 2 ≤ t) (hf : f = 1 ∨ f = 5) :
    (f * (4 ^ t - 1)) % 4 = 3 := by
  have div : 4 ∣ 4 ^ t := Nat.pow_dvd_pow 4 (show 1 ≤ t by omega)
  have ge : 16 ≤ 4 ^ t := Nat.pow_le_pow_right (by decide : 0 < 4) ht
  rcases hf with rfl | rfl <;> omega

/-- The signed equation bounds each coordinate without dividing a
possibly negative difference. -/
theorem shortProduct {A M u v : ℕ} (big : 0 < A)
    (hu : 0 < u) (small : M < A * A)
    (eq : A * (u * v) + u = M + v) : u * v ≤ A := by
  by_contra large
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show A + 1 ≤ u * v by omega)
  have bound := Nat.le_mul_of_pos_left v hu
  have step := Nat.le_mul_of_pos_left w big
  have expand : A * (u * v) = A * A + A + A * w := by rw [hw]; ring
  omega

theorem sameDigits {A i j u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (up : u ≤ A) (vp : v ≤ A) (eq : A * i + u = A * j + v) : u = v := by
  rcases Nat.lt_trichotomy i j with lt | e | gt
  · have bound := Nat.mul_le_mul_left A (show i + 1 ≤ j by omega)
    rw [Nat.mul_add, Nat.mul_one] at bound
    omega
  · rw [e] at eq
    omega
  · have bound := Nat.mul_le_mul_left A (show j + 1 ≤ i by omega)
    rw [Nat.mul_add, Nat.mul_one] at bound
    omega

/-- When D is a multiple of A, the signs force a forbidden square. -/
theorem largeScale {A w u v d h : ℕ} (pos : 0 < A)
    (hu : 0 < u) (hv : 0 < v) (prod : u * v ≤ A)
    (bad : w % 4 = 3) (ha : A = 2 ^ h) (hd : h ≤ d)
    (eq : A * (u * v) + u = 2 ^ d * w + v) : False := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hd
  rw [hj, Nat.pow_add, ← ha, Nat.mul_assoc A (2 ^ j) w] at eq
  have same := sameDigits hu hv ((Nat.le_mul_of_pos_right u hv).trans prod)
    ((Nat.le_mul_of_pos_left v hu).trans prod) eq
  rw [same] at eq
  exact notSquare bad j v (Nat.mul_left_cancel pos (Nat.add_right_cancel eq)).symm

/-- Above B, the remaining width U is already at least 2B. -/
theorem highWidth {A B D f u v : ℕ} (big : 16 ≤ B)
    (hf : f = 1 ∨ f = 5) (hu : 0 < u) (hv : 0 < v) (pos : 0 < D)
    (div : D * B * 2 ∣ A) (pa : 0 < A)
    (eq : A * (u * v) + u + f * D = f * D * B + v) : False := by
  have ge := Nat.le_of_dvd pa div
  have east := Nat.le_mul_of_pos_left v hu
  have north := Nat.le_mul_of_pos_right u hv
  rw [Nat.mul_assoc f D B] at eq
  have large := Nat.mul_le_mul_left D big
  have small : u * v ≤ 2 := by
    by_contra bad
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show 3 ≤ u * v by omega)
    have step := Nat.le_mul_of_pos_left w pa
    rw [hw, Nat.mul_add] at eq
    rcases hf with rfl | rfl <;> omega
  have initial := Nat.le_mul_of_pos_right A (Nat.mul_pos hu hv)
  rcases hf with rfl | rfl
  · omega
  · obtain ⟨z, hz⟩ := div
    have scaled : D * B * (2 * (z * (u * v))) + u + 5 * D = 5 * (D * B) + v := by
      rw [hz] at eq
      calc
        _ = D * B * 2 * z * (u * v) + u + 5 * D := by ring
        _ = _ := eq
    by_cases cut : z * (u * v) ≤ 2
    · have bound := Nat.mul_le_mul_left (D * B)
        (show 2 * (z * (u * v)) ≤ 4 by omega)
      omega
    · have bound := Nat.mul_le_mul_left (D * B)
        (show 6 ≤ 2 * (z * (u * v)) by omega)
      omega

/-- If two powers of two have dyadic positive difference D, they are
exactly D and 2D. No factorization of B - 1 is required. -/
theorem dyadicGap {u v j d : ℕ} (prod : u * v = 2 ^ j)
    (diff : u + 2 ^ d = v) : u = 2 ^ d ∧ v = 2 * 2 ^ d := by
  have du : u ∣ 2 ^ j := by rw [← prod]; exact Nat.dvd_mul_right _ _
  have dv : v ∣ 2 ^ j := by rw [← prod]; exact Nat.dvd_mul_left _ _
  obtain ⟨i, _, ui⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  obtain ⟨k, _, vk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  have positive : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have step : i + 1 ≤ k := by
    by_contra bad
    have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ i by omega)
    omega
  have even : u * 2 ∣ v := by
    rw [ui, vk, ← Nat.pow_succ]
    exact Nat.pow_dvd_pow 2 step
  obtain ⟨w, hw⟩ := even
  have pos : 0 < w := by
    by_contra bad
    rw [show w = 0 by omega, Nat.mul_zero] at hw
    omega
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le (show 1 ≤ w by omega)
  have gap : 2 ^ d = u * (1 + 2 * z) := by
    apply Nat.add_left_cancel (n := u)
    calc
      _ = u * 2 * (1 + z) := by rw [diff, ← hz, ← hw]
      _ = _ := by ring
  have one := FreeTrace.oddDivisor (u := 1 + 2 * z) (j := d)
    (by rw [gap]; exact Nat.dvd_mul_left _ _) (by omega)
  rw [one, Nat.mul_one] at gap
  omega

/-- The zero-carry case for f=5 would require two factors of five. -/
theorem fiveGap {u v j D : ℕ} (prod : u * v = 5 * 2 ^ j)
    (diff : u + 5 * D = v) : False := by
  have prime : Nat.Prime 5 := by decide
  have div : 5 ∣ u * v := by rw [prod]; exact Nat.dvd_mul_right _ _
  have parts := prime.dvd_mul.mp div
  have both : 5 ∣ u ∧ 5 ∣ v := by omega
  obtain ⟨z, hz⟩ := both.1
  rw [hz, Nat.mul_assoc] at prod
  have bad : 5 ∣ 2 ^ j := by
    rw [← Nat.mul_left_cancel (show 0 < 5 by decide) prod]
    exact dvd_mul_of_dvd_right both.2 z
  exact (by decide : ¬ 5 ∣ 2) (prime.dvd_of_dvd_pow bad)

/-- An equality A² = 2B would have binary exponents of opposite parity. -/
theorem parityGap (h t : ℕ) : (2 ^ h) * (2 ^ h) ≠ 2 * 4 ^ t := by
  have dy : (4 : ℕ) ^ t = 2 ^ (2 * t) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_mul]
  rw [← Nat.pow_add, dy, ← Nat.pow_succ']
  rcases lt_or_gt_of_ne (show h + h ≠ 2 * t + 1 by omega) with l | g
  · exact ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) l)
  · exact ne_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) g)

/-- Carry one forces the impossible equality handled by parityGap. -/
theorem carryOne {A D U h t j u v m : ℕ} (ha : A = 2 ^ h)
    (size : 4 ≤ A) (spread : 2 * D ≤ A)
    (scale : A = D * U) (width : 4 ^ t = U * 2 ^ j)
    (hv : 0 < v) (small : u * v ≤ A) (hm : 0 < m)
    (digits : u + D = v + m * A) (sum : u * v + m = 2 ^ j) : False := by
  have north := Nat.le_mul_of_pos_right u hv
  have one : m = 1 := by
    by_contra ne
    have step := Nat.mul_le_mul_right A (show 2 ≤ m by omega)
    omega
  rw [one, Nat.one_mul] at digits
  have single : v = 1 := by
    by_contra ne
    have step := Nat.mul_le_mul_left u (show 2 ≤ v by omega)
    omega
  rw [single, Nat.mul_one] at sum
  have exactJ : 2 ^ j = A := by
    rcases Nat.lt_trichotomy j h with l | e | g
    · have d := doubleStep l
      omega
    · rw [e, ha]
    · have tooBig : A + 1 < 2 ^ j := by
        refine Nat.lt_of_lt_of_le ?_ (doubleStep g)
        rw [← ha, Nat.mul_two]
        exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 4) size) A
      exact False.elim ((Nat.not_le_of_lt tooBig) (by omega))
  have two : D = 2 := by omega
  apply parityGap h t
  rw [← ha, width, exactJ]
  calc
    _ = (2 * U) * A := by rw [← two, ← scale]
    _ = _ := by ring

/-- Quantitative gap: the largest allowed J of form 5 * 2^j is
at most five eighths of A. -/
theorem fiveBound {A h j D u v m : ℕ} (ha : A = 2 ^ h)
    (size : 16 ≤ A) (spread : 2 * D ≤ A)
    (hv : 0 < v) (small : u * v ≤ A)
    (digits : u + 5 * D = v + m * A) (sum : u * v + m = 5 * 2 ^ j) :
    m ≤ 3 ∧ 8 * (5 * 2 ^ j) ≤ 5 * A := by
  have north := Nat.le_mul_of_pos_right u hv
  have cap : m ≤ 3 := by
    by_contra bad
    have step := Nat.mul_le_mul_right A (show 4 ≤ m by omega)
    omega
  have exp : j + 3 ≤ h := by
    by_contra bad
    have bound := Nat.pow_le_pow_right (show 0 < 2 by decide) (show h ≤ j + 2 by omega)
    rw [Nat.pow_add, show (2 : ℕ) ^ 2 = 4 by decide] at bound
    omega
  have good := Nat.pow_le_pow_right (show 0 < 2 by decide) exp
  rw [Nat.pow_add, show (2 : ℕ) ^ 3 = 8 by decide] at good
  omega

/-- Four or eight common residue classes suffice for the two short widths. -/
theorem shortResidues {D u v m j : ℕ} (sum : u * v + m = 5 * 2 ^ j)
    (modes : (4 ∣ D ∧ 4 ∣ 2 ^ j ∧ m = 1 ∧ u + D = v) ∨
      (8 ∣ D ∧ 8 ∣ 2 ^ j ∧ (m = 2 ∨ m = 3) ∧
        (u + D = v ∨ v + D = u))) : False := by
  have square := squareEight u
  rcases modes with left | right
  · have equal : v % 4 = u % 4 := by omega
    have same : u * v % 4 = u * u % 4 := by
      rw [Nat.mul_mod u v, Nat.mul_mod u u, equal]
    omega
  · have equal : v % 8 = u % 8 := by omega
    have same : u * v % 8 = u * u % 8 := by
      rw [Nat.mul_mod u v, Nat.mul_mod u u, equal]
    omega

theorem eightWidth {D d j u v m : ℕ} (hd : D = 2 ^ d)
    (size : 2 ≤ D) (hv : 0 < v) (hm : 0 < m)
    (digits : u + 5 * D = v + m * (D * 8))
    (sum : u * v + m = 5 * 2 ^ j) (cap : 2 ^ j ≤ D) : False := by
  have north := Nat.le_mul_of_pos_right u hv
  have one : m = 1 := by
    by_contra bad
    have step := Nat.mul_le_mul_right (D * 8) (show 2 ≤ m by omega)
    omega
  rw [one, Nat.one_mul] at digits
  have single : v = 1 := by
    by_contra bad
    have step := Nat.mul_le_mul_left u (show 2 ≤ v by omega)
    omega
  rw [single, Nat.mul_one] at sum
  by_cases lt : j < d
  · have step := doubleStep lt
    omega
  · have step := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ j by omega)
    omega

theorem carryFive {A D U d k h t j u v m : ℕ}
    (ha : A = 2 ^ h) (hd : D = 2 ^ d) (hk : U = 2 ^ k)
    (size : 16 ≤ A) (wide : 2 ≤ U) (ht : 2 ≤ t)
    (scale : A = D * U) (width : 4 ^ t = U * 2 ^ j)
    (hu : 0 < u) (hv : 0 < v) (small : u * v ≤ A) (hm : 0 < m)
    (digits : u + 5 * D = v + m * A) (sum : u * v + m = 5 * 2 ^ j) : False := by
  have spread : 2 * D ≤ A := by
    rw [scale, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left D wide
  obtain ⟨bound, cap⟩ := fiveBound ha size spread hv small digits sum
  have north := Nat.le_mul_of_pos_right u hv
  have high : 4 ≤ h := by
    by_contra bad
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show h ≤ 3 by omega)
    rw [show (2 : ℕ) ^ 3 = 8 by decide] at le
    omega
  have a16 : 16 ∣ A := by rw [ha]; exact Nat.pow_dvd_pow 2 high
  have b16 : 16 ∣ 4 ^ t := Nat.pow_dvd_pow 4 ht
  have pay := Nat.le_mul_of_pos_left A hm
  by_cases tall : 4 ≤ k
  · have lo : 16 ≤ U := by rw [hk]; exact Nat.pow_le_pow_right (by decide : 0 < 2) tall
    have ge := Nat.mul_le_mul_left D lo
    omega
  have kl : 1 ≤ k := by
    by_contra bad
    rw [show k = 0 by omega, Nat.pow_zero] at hk
    omega
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with e | e | e
  · have two : U = 2 := by rw [hk, e, Nat.pow_one]
    rw [two] at scale width
    have choices : m = 2 ∨ m = 3 := by
      by_contra bad
      rw [show m = 1 by omega, Nat.one_mul] at digits
      have east := Nat.le_mul_of_pos_left v hu
      omega
    refine shortResidues (D := D) sum (Or.inr ⟨by omega, by omega, choices, ?_⟩)
    rcases choices with two' | three'
    · rw [two'] at digits
      omega
    · rw [three'] at digits
      omega
  · have four : U = 4 := hk.trans ((congrArg (fun i : ℕ => 2 ^ i) e).trans (by decide))
    rw [four] at scale width
    have one : m = 1 := by
      by_contra bad
      have ge := Nat.mul_le_mul_right A (show 2 ≤ m by omega)
      omega
    rw [one, Nat.one_mul] at digits
    exact shortResidues (D := D) sum (Or.inl ⟨by omega, by omega, one, by omega⟩)
  · have eight : U = 8 := hk.trans ((congrArg (fun i : ℕ => 2 ^ i) e).trans (by decide))
    rw [eight] at scale
    rw [scale] at digits
    exact eightWidth hd (by omega) hv hm digits sum (by omega)

/-- B = U times a power of two. All carry comparisons are signed via
natural equalities; the right side of the product is never rounded. -/
theorem exactWidth {A D U d k h t j f u v : ℕ}
    (ha : A = 2 ^ h) (hd : D = 2 ^ d) (hk : U = 2 ^ k)
    (size : 4 ≤ A) (wide : 2 ≤ U) (ht : 2 ≤ t)
    (scale : A = D * U) (width : 4 ^ t = U * 2 ^ j)
    (hf : f = 1 ∨ f = 5) (avoid : f = 1 → 4 ^ t ≠ 2 * (A * D))
    (hu : 0 < u) (hv : 0 < v) (small : u * v ≤ A)
    (cap : D * (f * (4 ^ t - 1)) < A * A)
    (eq : A * (u * v) + u + f * D = f * D * 4 ^ t + v) : False := by
  have spread : 2 * D ≤ A := by
    rw [scale, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left D wide
  have grouped : f * D * 4 ^ t = A * (f * 2 ^ j) := by rw [width, scale]; ring
  rw [grouped] at eq
  have le : u * v ≤ f * 2 ^ j := by
    by_contra bad
    have step := Nat.mul_le_mul_left A (show f * 2 ^ j + 1 ≤ u * v by omega)
    rw [Nat.mul_add, Nat.mul_one] at step
    have east := Nat.le_mul_of_pos_left v hu
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le le
  have digits : u + f * D = v + m * A := by
    rw [hm, Nat.mul_add, Nat.mul_comm A m] at eq
    omega
  rcases hf with one | five
  · rw [one, Nat.one_mul] at hm digits
    by_cases zero : m = 0
    · rw [zero, Nat.zero_mul, Nat.add_zero] at digits
      rw [zero, Nat.add_zero] at hm
      have gap : u + 2 ^ d = v := by rw [← hd]; exact digits
      obtain ⟨lowDigit, highDigit⟩ := dyadicGap hm.symm gap
      rw [← hd] at lowDigit highDigit
      apply avoid one
      rw [width, hm, lowDigit, highDigit, scale]
      ring
    · exact carryOne ha size spread scale width hv small (by omega) digits hm.symm
  · rw [five] at hm digits cap
    by_cases zero : m = 0
    · rw [zero, Nat.zero_mul, Nat.add_zero] at digits
      rw [zero, Nat.add_zero] at hm
      exact fiveGap hm.symm digits
    have large : 16 ≤ A := by
      have bt : 16 ≤ 4 ^ t := Nat.pow_le_pow_right (by decide : 0 < 4) ht
      have pd : 0 < D := by rw [hd]; exact Nat.pow_pos (by decide)
      have base := Nat.le_mul_of_pos_left (5 * (4 ^ t - 1)) pd
      by_contra bad
      have low : h ≤ 3 := by
        by_contra big
        have high : 16 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 4 ≤ h by omega)
        omega
      have low' : A ≤ 8 := by rw [ha]; exact Nat.pow_le_pow_right (by decide : 0 < 2) low
      have sq : A * A ≤ 64 := Nat.mul_le_mul low' low'
      omega
    exact carryFive ha hd hk large wide ht scale width hu hv small (by omega) digits hm.symm

/-- Eliminate a putative pair by splitting first at D = A and then at
U = B. The equality U = B belongs to the integral carry case. -/
theorem obstruction {A D h d t f u v : ℕ}
    (ha : A = 2 ^ h) (hd : D = 2 ^ d) (size : 4 ≤ A)
    (ht : 2 ≤ t) (hf : f = 1 ∨ f = 5)
    (avoid : f = 1 → 4 ^ t ≠ 2 * (A * D))
    (hu : 0 < u) (hv : 0 < v)
    (limit : D * (f * (4 ^ t - 1)) ≤ A * A)
    (eq : A * (u * v) + u = D * (f * (4 ^ t - 1)) + v) : False := by
  have bad := tailMod ht hf
  have cap : D * (f * (4 ^ t - 1)) < A * A :=
    lt_of_le_of_ne limit (by rw [hd]; exact notSquare bad d A)
  have small := shortProduct (show 0 < A by omega) hu cap eq
  by_cases top : h ≤ d
  · rw [hd] at eq
    exact largeScale (by omega) hu hv small bad ha top eq
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show d ≤ h by omega)
  have scale : A = D * 2 ^ k := by rw [ha, hd, hk, Nat.pow_add]
  have wide : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
  have full : A * (u * v) + u + f * D = f * D * 4 ^ t + v := by
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 4 ^ t from
      Nat.pow_pos (by decide : 0 < 4))
    rw [eq, hw, Nat.add_sub_cancel_left]
    ring
  have dy : (4 : ℕ) ^ t = 2 ^ (2 * t) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_mul]
  by_cases high : 2 * t < k
  · have div : D * 4 ^ t * 2 ∣ A := by
      rw [scale, Nat.mul_assoc, dy, ← Nat.pow_succ]
      exact Nat.mul_dvd_mul_left D (Nat.pow_dvd_pow 2 high)
    have bt : 16 ≤ 4 ^ t := Nat.pow_le_pow_right (by decide : 0 < 4) ht
    exact highWidth bt hf hu hv (by rw [hd]; exact Nat.pow_pos (by decide)) div (by omega) full
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show k ≤ 2 * t by omega)
  have width : (4 : ℕ) ^ t = 2 ^ k * 2 ^ j := by rw [dy, hj, Nat.pow_add]
  exact exactWidth ha hd rfl size wide ht scale width hf avoid hu hv small cap full

/-- The integral cubic window, with both factor signs explicit.
No primality hypothesis on either factor is used here. -/
theorem noPair {h a t f r s : ℕ} (hh : 2 ≤ h) (ha : h ≤ a)
    (ht : 2 ≤ t) (hf : f = 1 ∨ f = 5)
    (hr : 1 < r) (hs : 1 < s)
    (shape : r * s + 1 = 2 ^ a * (f * (4 ^ t - 1)))
    (cube : r * s + 1 ≤ (2 ^ h) ^ 3)
    (avoid : f = 1 → 4 ^ t ≠ 2 * 2 ^ a)
    (dr : 2 ^ h ∣ r + 1) (ds : 2 ^ h ∣ s - 1) : False := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
  let A := 2 ^ h
  let D := 2 ^ d
  have size : 4 ≤ A := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have pos : 0 < A := by omega
  have splitPow : (2 : ℕ) ^ a = A * D := by rw [hd]; exact Nat.pow_add 2 h d
  rw [splitPow, Nat.mul_assoc A D] at shape
  rw [splitPow] at avoid
  have limit : D * (f * (4 ^ t - 1)) ≤ A * A := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← shape]
    calc
      _ ≤ A ^ 3 := cube
      _ = _ := by ring
  obtain ⟨u, eu⟩ := dr
  obtain ⟨v, ev⟩ := ds
  change r + 1 = A * u at eu
  change s - 1 = A * v at ev
  have hu : 0 < u := by
    by_contra bad
    rw [show u = 0 by omega, Nat.mul_zero] at eu
    omega
  have hv : 0 < v := by
    by_contra bad
    rw [show v = 0 by omega, Nat.mul_zero] at ev
    omega
  have es : A * v + 1 = s := by omega
  refine obstruction (h := h) (d := d) rfl rfl size ht hf avoid hu hv limit ?_
  apply Nat.mul_left_cancel pos
  calc
    _ = (A * u) * (A * v + 1) := by ring
    _ = (r + 1) * s := by rw [← eu, es]
    _ = r * s + 1 + A * v := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ = _ := by rw [shape, Nat.mul_add]

/-- Transport the zero to a genuine local factor, not to a presumed field. -/
theorem projected {h n p : ℕ} (hh : 2 ≤ h)
    (hp : p.Prime) (odd : 2 < p) (hd : p ∣ n)
    (x : ZMod n) (hit : FreeTrace.ladder x (h - 2) = 0) :
    2 ^ h ∣ p - 1 ∨ 2 ^ h ∣ p + 1 := by
  let g := ZMod.castHom hd (ZMod p)
  have branch := FreeTrace.signs hp odd (g x) (k := h - 2)
    (by rw [← FreeTrace.transfer, hit, map_zero])
  rwa [Nat.sub_add_cancel hh] at branch

/-- One signed true divisor is sufficient. In particular, the sign
of the complementary factor is forced without factoring it. -/
theorem fromSignedFactor {A n p : ℕ} (big : 1 < n) (total : A ∣ n + 1)
    (exclusion : ∀ r s : ℕ, 1 < r → 1 < s → r * s = n →
      A ∣ r + 1 → A ∣ s - 1 → False)
    (hp : p.Prime) (hd : p ∣ n)
    (branch : A ∣ p - 1 ∨ A ∣ p + 1) : n.Prime := by
  obtain ⟨s, eq⟩ := hd
  by_cases one : s = 1
  · rwa [eq, one, Nat.mul_one]
  have hs : 1 < s := by
    by_contra bad
    rw [show s = 0 by omega, Nat.mul_zero] at eq
    omega
  rw [eq] at total
  apply False.elim
  rcases branch with left | right
  · refine exclusion s p hs hp.one_lt ((Nat.mul_comm s p).trans eq.symm) ?_ left
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left left s)).mp
    rw [← Nat.add_assoc, ← Nat.add_one_mul, Nat.sub_add_cancel hp.pos]
    exact total
  · refine exclusion p s hp.one_lt hs eq.symm right ?_
    apply (Nat.dvd_add_right total).mp
    rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel (show 1 ≤ s by omega),
      ← Nat.add_one_mul]
    exact dvd_mul_of_dvd_left right s

theorem fromSignedClear {h n : ℕ} (hh : 2 ≤ h)
    (big : 1 < n) (total : 2 ^ h ∣ n + 1)
    (exclusion : ∀ r s : ℕ, 1 < r → 1 < s → r * s = n →
      2 ^ h ∣ r + 1 → 2 ^ h ∣ s - 1 → False)
    (x : ZMod n) (hit : FreeTrace.ladder x (h - 2) = 0) : n.Prime := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have oddp : 2 < p := by
    have odd : 2 ∣ n + 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ h by omega)) total
    have le := hp.two_le
    by_contra bad
    rw [show p = 2 by omega] at hd
    omega
  exact fromSignedFactor big total exclusion hp hd (projected hh hp oddp hd x hit)

/-- Deterministic soundness of the shorter free field. -/
theorem certify {h a t f n : ℕ} (hh : 2 ≤ h) (ha : h ≤ a)
    (ht : 2 ≤ t) (hf : f = 1 ∨ f = 5)
    (shape : n + 1 = 2 ^ a * (f * (4 ^ t - 1)))
    (cube : n + 1 ≤ (2 ^ h) ^ 3)
    (avoid : f = 1 → 4 ^ t ≠ 2 * 2 ^ a)
    (x : ZMod n) (hit : FreeTrace.ladder x (h - 2) = 0) : n.Prime := by
  have total : 2 ^ h ∣ n + 1 := by
    rw [shape]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha) _
  have big : 1 < n := by
    have low : 4 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    have le := Nat.le_of_dvd (Nat.succ_pos n) total
    omega
  refine fromSignedClear hh big total ?_ x hit
  intro r s hr hs eq dr ds
  exact noPair hh ha ht hf hr hs (by rw [eq, shape]) (by rw [eq]; exact cube) avoid dr ds

end BitRace.EF.FreeCubic

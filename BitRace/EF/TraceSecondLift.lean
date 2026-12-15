import BitRace.EF.TraceShift
import Mathlib.Tactic.Linarith

/-!
# A second integer lift for the sparse cubic trace

Write P=AD, D=2^d, A=2^a. The signed factor obstruction for
P^3-P-1 now applies when A ≥ 4D^4 and a ≥ 3. All sign cancellation
is over integers. The error terms are bounded without integer
division and the zero integer gap is not itself a contradiction.
No claim about the cost of producing the shifted field.
-/

namespace BitRace.EF.TraceSecondLift

open BitRace.EF.FreeTrace

section Lift

variable {D C x z t s Y m U : ℤ}

/-- Multiplying the signed small-end equation by x² fixes both signs
and the exact residual Y. -/
theorem remainder (hcut : t + x * z = D ^ 3)
    (eq : D ^ 4 * C * t = z ^ 2 + s * D * z - s * x)
    (res : Y = t ^ 2 - s * D * x * t - s * x ^ 3) :
    D ^ 4 * C * x ^ 2 * t = D ^ 6 + s * D ^ 4 * x - 2 * D ^ 3 * t + Y := by
  rw [res]
  linear_combination x ^ 2 * eq + (x * z + D ^ 3 - t + s * D * x) * hcut

theorem remainder_dvd
    (eq : D ^ 4 * C * x ^ 2 * t = D ^ 6 + s * D ^ 4 * x - 2 * D ^ 3 * t + Y) :
    D ^ 3 ∣ Y := by
  refine ⟨D * C * x ^ 2 * t - D ^ 3 - s * D * x + 2 * t, ?_⟩
  linear_combination -eq

/-- The minus sign needs z>D before the negative cross term can
absorb the x³ term. No upper bound on x is assumed. -/
theorem coarse (hd : 2 ≤ D) (hc : 4 ≤ C)
    (hx : 0 < x) (hz : 0 < z) (ht : 0 < t)
    (sg : s = -1 ∨ s = 1) (hcut : t + x * z = D ^ 3)
    (eq : D ^ 4 * C * t = z ^ 2 + s * D * z - s * x) :
    C * x ^ 2 * t ≤ D ^ 2 + x := by
  have pd : 0 < D := by omega
  have q : x * z < D ^ 3 := by omega
  have sq := mul_self_le_mul_self (mul_nonneg hx.le hz.le) q.le
  have scaled := congrArg (fun r : ℤ => x ^ 2 * r) eq
  change x ^ 2 * (D ^ 4 * C * t) = x ^ 2 * (z ^ 2 + s * D * z - s * x) at scaled
  apply le_of_mul_le_mul_left _ (pow_pos pd 4)
  rcases sg with neg | pos
  · rw [neg] at scaled eq
    have large : D < z := by
      by_contra h
      have low := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) hx.le
      have up := mul_le_mul_of_nonneg_right (show z ≤ D by omega) hz.le
      have wt := mul_le_mul hc (show 1 ≤ t by omega) (by decide) (by omega)
      have one := mul_le_mul_of_nonneg_left wt (pow_nonneg pd.le 4)
      have step := mul_le_mul_of_nonneg_right hd (pow_nonneg pd.le 3)
      linarith only [q, low, up, one, step, eq, hx]
    have bound : x ≤ D ^ 2 := by
      apply le_of_mul_le_mul_left _ pd
      have h := mul_le_mul_of_nonneg_left large.le hx.le
      linarith only [h, q]
    have small : x ≤ D * z := by
      have h := mul_le_mul_of_nonneg_left large.le pd.le
      linarith only [h, bound]
    have cross := mul_le_mul_of_nonneg_left small (sq_nonneg x)
    have extra := mul_nonneg (pow_nonneg pd.le 4) hx.le
    linarith only [sq, scaled, cross, extra]
  · rw [pos] at scaled
    have cross := mul_le_mul_of_nonneg_left q.le (mul_nonneg pd.le hx.le)
    have extra := pow_pos hx 3
    linarith only [sq, scaled, cross, extra]

theorem shrink (hd : 2 ≤ D) (hc : 4 ≤ C)
    (hx : 0 < x) (ht : 0 < t)
    (co : C * x ^ 2 * t ≤ D ^ 2 + x) :
    2 * x ≤ D ∧ 3 * x ^ 2 * t < D ^ 2 := by
  have wt := mul_le_mul hc (show 1 ≤ t by omega) (by decide) (by omega)
  have lo := mul_le_mul_of_nonneg_right wt (sq_nonneg x)
  have bound : 2 * x ≤ D := by
    by_contra h
    have diff := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * x - D by omega)
      (show 0 ≤ 2 * x + D by omega)
    linarith only [co, lo, diff, hx, hd]
  have term := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg x) ht.le)
  have dt := mul_le_mul_of_nonneg_right hd (show 0 ≤ D by omega)
  exact ⟨bound, by linarith only [bound, hd, dt, co, term]⟩

/-- First interval: t ≤ D/2 would give a nonzero multiple strictly
between −D³ and D³. -/
theorem low_excluded (hd : 2 ≤ D) (hx : 0 < x) (ht : 0 < t)
    (small : 2 * x ≤ D) (sg : s = -1 ∨ s = 1)
    (res : Y = t ^ 2 - s * D * x * t - s * x ^ 3)
    (dv : D ^ 3 ∣ Y) : D < 2 * t := by
  by_contra h
  have pd : 0 < D := by omega
  have low : 2 * t ≤ D := by omega
  have a := mul_self_le_mul_self (show 0 ≤ 2 * t by omega) low
  have b := mul_le_mul_of_nonneg_left
    (mul_le_mul small low (by omega) pd.le) pd.le
  have c := pow_le_pow_left₀ (show 0 ≤ 2 * x by omega) small 3
  have shift := mul_le_mul_of_nonneg_right hd (sq_nonneg D)
  have upper : t ^ 2 + D * x * t + x ^ 3 < D ^ 3 := by
    have := pow_pos pd 3
    linarith only [a, b, c, shift, this]
  have dx := mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) pd.le
  have mid := mul_le_mul_of_nonneg_right (show t ≤ D * x by omega) ht.le
  have cub := pow_pos hx 3
  have sq := sq_nonneg t
  have cut : -(D ^ 3) < Y ∧ Y < D ^ 3 ∧ Y ≠ 0 := by
    rcases sg with neg | pos
    · rw [neg] at res
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [res, upper, mid, cub, sq]
    · rw [pos] at res
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [res, upper, mid, cub, sq]
  exact cut.2.2 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by omega))

theorem late_bounds (hd : 2 ≤ D) (hx : 0 < x) (ht : 0 < t)
    (small : 2 * x ≤ D) (co : C * x ^ 2 * t ≤ D ^ 2 + x)
    (mass : 3 * x ^ 2 * t < D ^ 2) (late : D < 2 * t)
    (even : ∃ v, D = 2 * v) :
    C < 2 * D ∧ 3 * x ^ 2 < 2 * D ∧ 3 * t < D ^ 2 := by
  have pd : 0 < D := by omega
  have sq : 1 ≤ x ^ 2 := by
    have h := mul_self_le_mul_self (show (0 : ℤ) ≤ 1 by decide) (show 1 ≤ x by omega)
    linarith only [h]
  have one := mul_le_mul_of_nonneg_right sq ht.le
  have cap : C < 2 * D := by
    obtain ⟨v, hv⟩ := even
    by_contra bad
    have low := mul_le_mul_of_nonneg_left (show D + 2 ≤ 2 * t by omega) pd.le
    have wide := mul_le_mul_of_nonneg_right (show 2 * D ≤ C by omega)
      (mul_nonneg (sq_nonneg x) ht.le)
    have cross := mul_le_mul_of_nonneg_left one pd.le
    linarith only [low, wide, cross, small, hd, co]
  have tiny : 3 * x ^ 2 < 2 * D := by
    apply lt_of_mul_lt_mul_left _ pd.le
    have w := mul_le_mul_of_nonneg_right late.le (sq_nonneg x)
    linarith only [w, mass]
  exact ⟨cap, tiny, by linarith only [one, mass]⟩

/-- The three unsigned contributions are bounded by 1/9, 1/6 and
1/18 of D⁴. Keep the strict inequality in the first contribution. -/
theorem unsigned_bound (hd : 4 ≤ D) (hx : 0 < x) (ht : 0 < t)
    (small : 2 * x ≤ D) (tiny : 3 * x ^ 2 < 2 * D)
    (mass : 3 * x ^ 2 * t < D ^ 2) :
    3 * x ^ 2 * (t ^ 2 + D * x * t + x ^ 3) < D ^ 4 := by
  have pd : 0 < D := by omega
  have sq := sq_nonneg x
  have base := mul_nonneg sq ht.le
  have one : 1 ≤ x ^ 2 := by
    have h := mul_self_le_mul_self (show (0 : ℤ) ≤ 1 by decide) (show 1 ≤ x by omega)
    linarith only [h]
  have first : 9 * x ^ 2 * t ^ 2 < D ^ 4 := by
    have low := mul_le_mul_of_nonneg_right one (sq_nonneg (x * t))
    have cover := mul_self_lt_mul_self (show 0 ≤ 3 * x ^ 2 * t by linarith only [base]) mass
    linarith only [low, cover]
  have second : 6 * D * x ^ 3 * t ≤ D ^ 4 := by
    have cover := mul_le_mul mass.le small (by omega) (sq_nonneg D)
    have child := mul_le_mul_of_nonneg_left cover pd.le
    linarith only [child]
  have third : 18 * x ^ 5 ≤ D ^ 4 := by
    have cover := mul_self_le_mul_self (show 0 ≤ 3 * x ^ 2 by omega) tiny.le
    have left := mul_le_mul_of_nonneg_right cover hx.le
    have mid := mul_le_mul_of_nonneg_right small (sq_nonneg D)
    have right := mul_le_mul_of_nonneg_right hd (pow_nonneg pd.le 3)
    linarith only [left, mid, right]
  linarith only [first, second, third]


theorem signed_bounds (hd : 4 ≤ D) (hx : 0 < x) (ht : 0 < t)
    (sg : s = -1 ∨ s = 1)
    (res : Y = t ^ 2 - s * D * x * t - s * x ^ 3)
    (bound : 3 * x ^ 2 * (t ^ 2 + D * x * t + x ^ 3) < D ^ 4) :
    -(D ^ 4) < 3 * x ^ 2 * Y ∧ 3 * x ^ 2 * Y < D ^ 4 ∧
    -(D ^ 5) < 12 * Y ∧ 12 * Y < D ^ 5 := by
  let B := t ^ 2 + D * x * t + x ^ 3
  have pd : 0 < D := by omega
  have cross := mul_pos (mul_pos pd hx) ht
  have cube := pow_pos hx 3
  have square := sq_nonneg t
  have signs : -B ≤ Y ∧ Y ≤ B := by
    dsimp only [B]
    rcases sg with neg | pos
    · rw [neg] at res
      constructor <;> linarith only [res, cross, cube, square]
    · rw [pos] at res
      constructor <;> linarith only [res, cross, cube, square]
  have one : 1 ≤ x ^ 2 := by
    have h := mul_self_le_mul_self (show (0 : ℤ) ≤ 1 by decide) (show 1 ≤ x by omega)
    linarith only [h]
  have posB : 0 ≤ B := by dsimp only [B]; linarith only [cross, cube, square]
  have a := mul_le_mul_of_nonneg_left signs.1 (sq_nonneg x)
  have b := mul_le_mul_of_nonneg_left signs.2 (sq_nonneg x)
  have big := mul_le_mul_of_nonneg_right one posB
  have lo := mul_le_mul_of_nonneg_right hd (pow_nonneg pd.le 4)
  change 3 * x ^ 2 * B < D ^ 4 at bound
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [a, bound]
  · linarith only [b, bound]
  · linarith only [signs.1, big, lo, bound]
  · linarith only [signs.2, big, lo, bound]

/-- m is signed. The first coefficient is C, not x²C. -/
theorem balance (base : D = C * U) (defm : m = D * U - x ^ 2 * t)
    (eq : D ^ 4 * C * x ^ 2 * t = D ^ 6 + s * D ^ 4 * x - 2 * D ^ 3 * t + Y) :
    D ^ 4 * C * m = -s * D ^ 4 * x + 2 * D ^ 3 * t - Y := by
  rw [defm]
  linear_combination -D ^ 5 * base - eq

theorem balance_bound (hd : 4 ≤ D) (hc : 4 ≤ C) (hx : 0 < x) (ht : 0 < t)
    (sg : s = -1 ∨ s = 1) (small : 2 * x ≤ D) (ts : 3 * t < D ^ 2)
    (eq : D ^ 4 * C * m = -s * D ^ 4 * x + 2 * D ^ 3 * t - Y)
    (yl : -(D ^ 5) < 12 * Y) (yr : 12 * Y < D ^ 5) :
    -5 * D ≤ 16 * m ∧ 16 * m ≤ 5 * D := by
  have pd : 0 < D := by omega
  have wt := mul_pos (pow_pos pd 4) (show 0 < C by omega)
  have a := mul_le_mul_of_nonneg_right small (pow_nonneg pd.le 4)
  have b := mul_le_mul_of_nonneg_right ts.le (pow_nonneg pd.le 3)
  have c := mul_le_mul_of_nonneg_right hc (pow_nonneg pd.le 5)
  have p := mul_pos (pow_pos pd 4) hx
  have q := mul_pos (pow_pos pd 3) ht
  have r := pow_pos pd 5
  rcases sg with neg | pos
  · rw [neg] at eq
    constructor <;> apply le_of_mul_le_mul_left _ wt <;>
      linarith only [a, b, c, p, q, r, yl, yr, eq]
  · rw [pos] at eq
    constructor <;> apply le_of_mul_le_mul_left _ wt <;>
      linarith only [a, b, c, p, q, r, yl, yr, eq]

/-- Second interval: the integral coefficient has absolute value
less than 5/8 + 1/3. The remainder must vanish independently. -/
theorem integer_gap (hd : 4 ≤ D)
    (defm : m = D * U - x ^ 2 * t)
    (eq : D ^ 4 * C * m = -s * D ^ 4 * x + 2 * D ^ 3 * t - Y)
    (h₁ : -5 * D ≤ 16 * m) (h₂ : 16 * m ≤ 5 * D)
    (yl : -(D ^ 4) < 3 * x ^ 2 * Y) (yr : 3 * x ^ 2 * Y < D ^ 4) :
    x ^ 2 * (C * m + s * x) = 2 * U ∧ 2 * D ^ 3 * m + x ^ 2 * Y = 0 := by
  let T := x ^ 2 * (C * m + s * x) - 2 * U
  have bridge : D ^ 4 * T + 2 * D ^ 3 * m + x ^ 2 * Y = 0 := by
    dsimp only [T]
    linear_combination x ^ 2 * eq + 2 * D ^ 3 * defm
  have pd : 0 < D := by omega
  have l := mul_le_mul_of_nonneg_left h₁ (pow_nonneg pd.le 3)
  have r := mul_le_mul_of_nonneg_left h₂ (pow_nonneg pd.le 3)
  have p := pow_pos pd 4
  have lower : -1 < T := by
    apply lt_of_mul_lt_mul_left _ p.le
    linarith only [bridge, r, yr, p]
  have upper : T < 1 := by
    apply lt_of_mul_lt_mul_left _ p.le
    linarith only [bridge, l, yl, p]
  have zero : T = 0 := by omega
  rw [zero, mul_zero, zero_add] at bridge
  exact ⟨sub_eq_zero.mp zero, bridge⟩

/-- A positive odd signed divisor of a power of two is one. -/
theorem odd_factor {q : ℤ} (pos : 0 < q) (odd : ∃ k : ℤ, q = 2 * k + 1)
    (e : ℕ) (dvd : q ∣ 2 ^ e) : q = 1 := by
  induction e with
  | zero =>
    rw [pow_zero] at dvd
    by_contra bad
    have : (1 : ℤ) = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega)
    omega
  | succ e ih =>
    obtain ⟨k, hk⟩ := odd
    obtain ⟨w, hw⟩ := dvd
    rw [pow_succ] at hw
    apply ih
    refine ⟨2 ^ e - k * w, ?_⟩
    linear_combination -k * hw - 2 ^ e * hk

/-- T=0 is not sufficient on its own: the residual at the remaining
dyadic endpoint is strictly negative. -/
theorem dyadic_tail {e : ℕ} (posC : 0 < C) (hx : 0 < x)
    (even : ∃ v, D = 2 * v) (four : ∃ c, C = 4 * c)
    (dyad : U = 2 ^ e) (sg : s = -1 ∨ s = 1)
    (res : Y = t ^ 2 - s * D * x * t - s * x ^ 3)
    (defm : m = D * U - x ^ 2 * t)
    (zero : x ^ 2 * (C * m + s * x) = 2 * U)
    (rem0 : 2 * D ^ 3 * m + x ^ 2 * Y = 0) : False := by
  obtain ⟨v, hv⟩ := even
  obtain ⟨c, hc⟩ := four
  let w := v * (C * m + s * x) - t
  have wm : m = x ^ 2 * w := by
    dsimp only [w]
    linear_combination defm + U * hv - v * zero
  let q := C * x * w + s
  have mul : x ^ 3 * q = 2 ^ (e + 1) := by
    dsimp only [q]
    have target : (2 : ℤ) ^ (e + 1) = 2 * U := by rw [pow_succ', ← dyad]
    rw [target]
    linear_combination zero - x ^ 2 * C * wm
  have odd : ∃ k : ℤ, q = 2 * k + 1 := by
    dsimp only [q]
    rw [hc]
    rcases sg with neg | pos
    · refine ⟨2 * c * x * w - 1, ?_⟩
      rw [neg]
      ring
    · refine ⟨2 * c * x * w, ?_⟩
      rw [pos]
      ring
  have posq : 0 < q := by
    apply lt_of_mul_lt_mul_left _ (pow_nonneg hx.le 3)
    rw [mul_zero, mul]
    exact pow_pos (by decide) _
  have eq := odd_factor posq odd (e + 1) (by rw [← mul]; exact dvd_mul_left _ _)
  have part : 4 * (c * x * w) + s = 1 := by
    dsimp only [q] at eq
    rw [hc] at eq
    linarith only [eq]
  have sign : s = 1 := by omega
  have cm : C * m = 0 := by
    have qs : C * x * w = 0 := by
      dsimp only [q] at eq
      omega
    rw [wm]
    linear_combination x * qs
  have mz : m = 0 := (mul_eq_zero.mp cm).resolve_left (ne_of_gt posC)
  have edge : D * x = 2 * t := by
    rw [mz, mul_zero, zero_add, sign, one_mul] at zero
    apply mul_left_cancel₀ (ne_of_gt (pow_pos hx 2))
    linear_combination D * zero - 2 * defm + 2 * mz
  have ym : Y < 0 := by
    rw [sign] at res
    have lhs := congrArg (fun a : ℤ => a * t) edge
    have sq := sq_nonneg t
    have cu := pow_pos hx 3
    linarith only [res, lhs, sq, cu]
  rw [mz, mul_zero, zero_add] at rem0
  exact (ne_of_lt (mul_neg_of_pos_of_neg (pow_pos hx 2) ym)) rem0

end Lift


theorem signed_exclusion {D C x z t s : ℤ} {d c : ℕ}
    (pd : D = 2 ^ d) (pc : C = 2 ^ c) (hd : 1 ≤ d) (hc : 2 ≤ c)
    (hx : 0 < x) (hz : 0 < z) (ht : 0 < t)
    (sg : s = -1 ∨ s = 1) (hcut : t + x * z = D ^ 3)
    (eq : D ^ 4 * C * t = z ^ 2 + s * D * z - s * x) : False := by
  have d2 : 2 ≤ D := by
    rw [pd]
    exact pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) hd
  have c4 : 4 ≤ C := by
    rw [pc]
    exact pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) hc
  have even : ∃ v, D = 2 * v := by
    refine ⟨2 ^ (d - 1), ?_⟩
    rw [pd, ← pow_succ', Nat.sub_add_cancel hd]
  have four : ∃ k, C = 4 * k := by
    refine ⟨2 ^ (c - 2), ?_⟩
    rw [pc, show (4 : ℤ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le hc]
  let Y := t ^ 2 - s * D * x * t - s * x ^ 3
  have res : Y = t ^ 2 - s * D * x * t - s * x ^ 3 := rfl
  have e := remainder hcut eq res
  have co := coarse d2 c4 hx hz ht sg hcut eq
  obtain ⟨small, mass⟩ := shrink d2 c4 hx ht co
  have late := low_excluded d2 hx ht small sg res (remainder_dvd e)
  obtain ⟨cap, tiny, ts⟩ := late_bounds d2 hx ht small co mass late even
  have index : c ≤ d := by
    by_contra bad
    have h := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) (show d + 1 ≤ c by omega)
    rw [pow_succ', ← pd, ← pc] at h
    omega
  have d4 : 4 ≤ D := by
    rw [pd]
    exact pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) (Nat.le_trans hc index)
  let U : ℤ := 2 ^ (d - c)
  have base : D = C * U := by
    dsimp only [U]
    rw [pc, pd, ← pow_add, Nat.add_sub_of_le index]
  let m := D * U - x ^ 2 * t
  have defm : m = D * U - x ^ 2 * t := rfl
  have bal := balance base defm e
  have bd := unsigned_bound d4 hx ht small tiny mass
  obtain ⟨yl, yr, a, b⟩ := signed_bounds d4 hx ht sg res bd
  obtain ⟨ml, mr⟩ := balance_bound d4 c4 hx ht sg small ts bal a b
  obtain ⟨zero, rest⟩ := integer_gap d4 defm bal ml mr yl yr
  exact dyadic_tail (e := d - c) (by omega) hx even four rfl sg res defm zero rest

/-- Convert the two natural-number signs only after t is known positive. -/
theorem branch {A D z x t a d : ℕ}
    (pa : A = 2 ^ a) (pd : D = 2 ^ d) (hd : 1 ≤ d) (limit : 4 * d + 2 ≤ a)
    (hz : 0 < z) (hx : 0 < x) (ht : 0 < t) (hcut : t + x * z = D ^ 3)
    (eq : A * t + D * z = z * z + x ∨ A * t + x = z * z + D * z) : False := by
  let C : ℕ := 2 ^ (a - 4 * d)
  have width : A = D ^ 4 * C := by
    dsimp only [C]
    rw [pd, pa, ← Nat.pow_mul, Nat.mul_comm d 4, ← Nat.pow_add,
      Nat.add_sub_of_le (show 4 * d ≤ a by omega)]
  have dm : (D : ℤ) = 2 ^ d := by exact_mod_cast pd
  have cm : (C : ℤ) = 2 ^ (a - 4 * d) := by
    dsimp only [C]
    exact_mod_cast (rfl : 2 ^ (a - 4 * d) = (2 : ℕ) ^ (a - 4 * d))
  have sp : (t : ℤ) + (x : ℤ) * z = (D : ℤ) ^ 3 := by exact_mod_cast hcut
  have useSign (s : ℤ) (sg : s = -1 ∨ s = 1)
      (e : (D : ℤ) ^ 4 * C * t = (z : ℤ) ^ 2 + s * D * z - s * x) : False :=
    signed_exclusion dm cm hd (show 2 ≤ a - 4 * d by omega)
      (show (0 : ℤ) < x by omega) (show (0 : ℤ) < z by omega) (show (0 : ℤ) < t by omega)
      sg sp e
  rw [width] at eq
  rcases eq with left | right
  · have q : (D : ℤ) ^ 4 * C * t + (D : ℤ) * z = (z : ℤ) * z + x := by exact_mod_cast left
    apply useSign (-1) (Or.inl rfl)
    linarith only [q]
  · have q : (D : ℤ) ^ 4 * C * t + x = (z : ℤ) * z + (D : ℤ) * z := by exact_mod_cast right
    apply useSign 1 (Or.inr rfl)
    linarith only [q]

theorem height {A D a d : ℕ} (pa : A = 2 ^ a) (pd : D = 2 ^ d)
    (limit : 4 * d + 2 ≤ a) : D ^ 3 < A := by
  rw [pa, pd, ← Nat.pow_mul]
  have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (show d * 3 + 1 ≤ a by omega)
  rw [Nat.pow_succ'] at h
  have := Nat.two_pow_pos (d * 3)
  omega

theorem positive {A D u k a d : ℕ} (pa : A = 2 ^ a) (pd : D = 2 ^ d)
    (hd : 1 ≤ d) (limit : 4 * d + 2 ≤ a) (hu : 0 < u) (hk : 0 < k)
    (eq : A * (k * u) + u * u + k = A * D ^ 3 + D * u) : False := by
  have pos : 0 < D := by rw [pd]; exact Nat.two_pow_pos d
  have high := height pa pd limit
  have d2 := Nat.pow_le_pow_right pos (show 2 ≤ 3 by decide)
  rw [Nat.pow_two] at d2
  have lower : D * u ≤ u * u + D * D := by
    rcases Nat.le_total D u with le | le
    · have := Nat.mul_le_mul_right u le
      omega
    · have := Nat.mul_le_mul_left D le
      omega
  have le : k * u ≤ D ^ 3 := by
    by_contra bad
    have b := Nat.mul_le_mul_left A (show D ^ 3 + 1 ≤ k * u by omega)
    rw [Nat.mul_add, Nat.mul_one] at b
    omega
  obtain ⟨t, et⟩ := Nat.exists_eq_add_of_le le
  rw [et, Nat.mul_add] at eq
  have ht : 0 < t := by
    by_contra bad
    rw [show t = 0 by omega, Nat.mul_zero] at eq
    apply TraceShift.positive (A := 2 * D ^ 6) pos (Nat.le_refl _) hu hk
    rw [show k * u = D ^ 3 by omega]
    omega
  exact branch pa pd hd limit hu hk ht (by omega) (Or.inl (by omega))

theorem negative {A D v h a d : ℕ} (pa : A = 2 ^ a) (pd : D = 2 ^ d)
    (hd : 1 ≤ d) (limit : 4 * d + 2 ≤ a) (hv : 0 < v) (hh : 0 < h)
    (eq : A * (h * v) + v * v + D * v = A * D ^ 3 + h) : False := by
  have high := height pa pd limit
  have vv := Nat.mul_pos hv hv
  have hh' := Nat.le_mul_of_pos_right h hv
  have le : h * v ≤ D ^ 3 := by
    by_contra bad
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show D ^ 3 + 1 ≤ h * v by omega)
    have ge := Nat.le_mul_of_pos_left t (show 0 < A by omega)
    have ex : A * (h * v) = A * D ^ 3 + A + A * t := by rw [ht]; ring
    omega
  obtain ⟨t, et⟩ := Nat.exists_eq_add_of_le le
  rw [et, Nat.mul_add] at eq
  have ht : 0 < t := by
    by_contra bad
    rw [show t = 0 by omega, Nat.mul_zero] at eq
    apply TraceShift.negative (A := 2 * D ^ 6) pd (Nat.le_refl _) hv hh
    rw [show h * v = D ^ 3 by omega]
    omega
  exact branch pa pd hd limit hv hh ht (by omega) (Or.inr (by omega))

theorem noPair {A D a d r s : ℕ} (pa : A = 2 ^ a) (pd : D = 2 ^ d)
    (big : 8 ≤ A) (hd : 1 ≤ d) (limit : 4 * d + 2 ≤ a)
    (hr : 1 < r) (hs : 1 < s) (shape : r * s + A * D + 1 = (A * D) ^ 3)
    (dr : A ∣ r - 1) (ds : A ∣ s + 1) : False := by
  obtain ⟨u, eu⟩ := dr
  obtain ⟨v, ev⟩ := ds
  have er : A * u + 1 = r := by omega
  have hu : 0 < u := by
    by_contra bad
    rw [show u = 0 by omega, Nat.mul_zero] at eu
    omega
  have hv : 0 < v := by
    by_contra bad
    rw [show v = 0 by omega, Nat.mul_zero] at ev
    omega
  have eq : A * (u * v) + v + D = A * (A * D ^ 3) + u := by
    apply Nat.mul_left_cancel (show 0 < A by omega)
    calc
      _ = (A * u + 1) * (A * v) + A * D := by ring
      _ = r * (s + 1) + A * D := by rw [er, ← ev]
      _ = r * s + A * D + 1 + A * u := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ = _ := by rw [shape]; ring
  rcases Nat.lt_trichotomy (u * v) (A * D ^ 3) with lt | equal | gt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le lt.le
    have h : A * (A * D ^ 3) = A * (u * v) + A * k := by rw [hk, Nat.mul_add]
    have side : v + D = A * k + u := by omega
    apply positive (u := u) (k := k) pa pd hd limit hu (by omega)
    calc
      _ = (A * k + u) * u + k := by ring
      _ = (v + D) * u + k := by rw [side]
      _ = u * v + k + D * u := by ring
      _ = _ := by rw [← hk]
  · rw [equal] at eq
    exact TraceShift.same pa pd big (u := u) (v := v) (by omega) equal
  · obtain ⟨h, hh⟩ := Nat.exists_eq_add_of_le gt.le
    have ex : A * (u * v) = A * (A * D ^ 3) + A * h := by rw [hh, Nat.mul_add]
    have side : A * h + v + D = u := by omega
    apply negative (v := v) (h := h) pa pd hd limit hv (by omega)
    calc
      _ = (A * h + v + D) * v := by ring
      _ = _ := by rw [side, hh]

/-- No assumption about the origin of x. The sole large trace in the
verifier has only a−2 steps, even when d is positive. -/
theorem independent {a d n : ℕ} (big : 3 ≤ a) (limit : 4 * d + 2 ≤ a)
    (shape : n + 2 ^ (a + d) + 1 = (2 ^ (a + d)) ^ 3)
    (x : ZMod n) (hit : ladder x (a - 2) = 0) : n.Prime := by
  let A := 2 ^ a
  let D := 2 ^ d
  have size : 8 ≤ A := Nat.pow_le_pow_right (show 0 < 2 by decide) big
  by_cases hd0 : d = 0
  · exact TraceShift.independent (d := d) big (by omega) shape x hit
  have posD : 1 ≤ d := by omega
  rw [Nat.pow_add] at shape
  change n + A * D + 1 = (A * D) ^ 3 at shape
  have total : A ∣ n + 1 := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right A D)).mp
    rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc, shape]
    rw [show 3 = (2 : ℕ) + 1 by decide, Nat.pow_succ]
    exact dvd_mul_of_dvd_right (Nat.dvd_mul_right A D) _
  have odd : 2 ∣ n + 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ a by omega)) total
  have pos : 1 < n := by
    have := Nat.le_of_dvd (Nat.succ_pos n) total
    omega
  obtain ⟨ℓ, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have large : 2 < ℓ := by
    have le := hp.two_le
    by_contra bad
    rw [show ℓ = 2 by omega] at hd
    omega
  let f := ZMod.castHom hd (ZMod ℓ)
  have branch := signs hp large (f x) (k := a - 2) (by rw [← transfer, hit, map_zero])
  rw [Nat.sub_add_cancel (show 2 ≤ a by omega)] at branch
  obtain ⟨m, eq⟩ := hd
  by_cases one : m = 1
  · rwa [eq, one, Nat.mul_one]
  have hm : 1 < m := by
    by_contra bad
    rw [show m = 0 by omega, Nat.mul_zero] at eq
    omega
  rw [eq] at total shape
  apply False.elim
  rcases branch with left | right
  · apply noPair (a := a) (d := d) rfl rfl size posD limit hp.one_lt hm shape left
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left left m)).mp
    rw [← Nat.add_assoc, ← Nat.add_one_mul, Nat.sub_add_cancel hp.pos]
    exact total
  · rw [Nat.mul_comm ℓ m] at shape
    refine noPair (a := a) (d := d) rfl rfl size posD limit hm hp.one_lt shape ?_ right
    apply (Nat.dvd_add_right total).mp
    rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel (show 1 ≤ m by omega),
      ← Nat.add_one_mul]
    exact dvd_mul_of_dvd_left right m

/-- The largest movement given by 5d+2 ≤ j. Only the verifier depth
changes, and the shifted generator is still responsible for its prefix. -/
def moved (j : ℕ) := (j - 2) / 5

theorem guarded {j n : ℕ} (big : 3 ≤ j)
    (shape : n + 2 ^ j + 1 = (2 ^ j) ^ 3)
    (x : ZMod n) (hit : ladder x (j - moved j - 2) = 0) : n.Prime := by
  have bound : 4 * moved j + 2 ≤ j - moved j := by unfold moved; omega
  have width : 3 ≤ j - moved j := by unfold moved; omega
  refine independent width bound ?_ x hit
  rwa [Nat.sub_add_cancel (show moved j ≤ j by omega)]

end BitRace.EF.TraceSecondLift

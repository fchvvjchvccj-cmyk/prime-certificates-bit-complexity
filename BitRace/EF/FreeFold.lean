import BitRace.EF.FreeTrace

/-!
# A single free trace for two folded input shapes

Put P = 2^a, B = 4^t, n + 1 = P f (B - 1), with a,t at least two
and f equal to one or five. The sufficient test uses f B < 27 P and
two explicit shape exclusions. It does not test integer squares.
No conic witness, predetermined seed, primality of a cofactor or
procedure for manufacturing the input trace is assumed.
This is a soundness result, not a generator or an execution bound.
-/

namespace BitRace.EF.FreeFold

/-- Below P, the signed discrepancy is strictly shorter than B. -/
theorem below {P B f u v : ℕ} (minB : 16 ≤ B)
    (hf : f = 1 ∨ f = 5) (hu : 0 < u) (hv : 0 < v)
    (pos : 0 < P) (div : B * 2 ∣ P)
    (eq : P * (u * v) + u + f = f * B + v) : False := by
  obtain ⟨z, hz⟩ := div
  by_cases zero : z = 0
  · rw [zero, Nat.mul_zero] at hz
    omega
  have ge : B * 2 ≤ P := by
    rw [hz]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have east := Nat.le_mul_of_pos_left v hu
  have north := Nat.le_mul_of_pos_right u hv
  have small : u * v ≤ 2 := by
    by_contra h
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show 3 ≤ u * v by omega)
    have step := Nat.le_mul_of_pos_left w (show 0 < P by omega)
    rw [hw, Nat.mul_add] at eq
    rcases hf with rfl | rfl <;> omega
  have bounds : v ≤ 2 ∧ u + f ≤ 7 := by omega
  have tight : B * (2 * (z * (u * v))) + (u + f) = B * f + v := by
    rw [hz] at eq
    calc
      _ = B * 2 * z * (u * v) + u + f := by ring
      _ = _ := by rw [eq, Nat.mul_comm f B]
  rcases Nat.lt_trichotomy (2 * (z * (u * v))) f with l | e | g
  · have h := Nat.mul_le_mul_left B (show 2 * (z * (u * v)) + 1 ≤ f by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  · omega
  · have h := Nat.mul_le_mul_left B (show f + 1 ≤ 2 * (z * (u * v)) by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega

/-- With no carry, f=5 would force a second factor of five.
For f=1, two consecutive powers of two must be one and two. -/
theorem noCarry {j f u v : ℕ} (hf : f = 1 ∨ f = 5)
    (hu : 0 < u) (diff : u + f = v)
    (prod : u * v = f * 2 ^ j) : f = 1 ∧ u * v = 2 := by
  rcases hf with rfl | rfl
  · rw [Nat.one_mul] at prod
    by_cases even : 2 ∣ u
    · have d : v ∣ 2 ^ j := by rw [← prod]; exact Nat.dvd_mul_left _ _
      have h := FreeTrace.oddDivisor d (by omega)
      omega
    · have d : u ∣ 2 ^ j := by rw [← prod]; exact Nat.dvd_mul_right _ _
      have h := FreeTrace.oddDivisor d even
      rw [h, Nat.one_mul]
      omega
  · have prime : Nat.Prime 5 := by decide
    have h : 5 ∣ u * v := by rw [prod]; exact Nat.dvd_mul_right _ _
    have one := prime.dvd_mul.mp h
    have both : 5 ∣ u ∧ 5 ∣ v := by omega
    obtain ⟨z, hz⟩ := both.1
    have d : 5 ∣ 2 ^ j := by
      rw [hz, Nat.mul_assoc] at prod
      rw [← Nat.mul_left_cancel (show 0 < 5 by decide) prod]
      exact dvd_mul_of_dvd_right both.2 z
    exact False.elim ((by decide : ¬ 5 ∣ 2) (prime.dvd_of_dvd_pow d))

/-- The only small positive-carry candidates above P=4 are
(P,J,f)=(8,10,5) and (16,20,5). -/
theorem smallTable {a t P B J f : ℕ} (pdef : P = 2 ^ a) (bdef : B = 4 ^ t)
    (lo : 8 ≤ P) (ht : 2 ≤ t) (hf : f = 1 ∨ f = 5)
    (rel : P * J = f * B) (cap : J < 27) :
    J < P + f ∧ (J + f ≤ P + 1 ∨
      (P = 8 ∧ J = 10 ∧ f = 5) ∨ (P = 16 ∧ J = 20 ∧ f = 5)) := by
  by_cases large : 32 ≤ P
  · omega
  have pa : P = 8 ∨ P = 16 := by
    have h : a < 5 := by
      by_contra big
      have high : 32 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ a by omega)
      omega
    have l : 3 ≤ a := by
      by_contra low
      have low' : 2 ^ a ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 2 by omega)
      omega
    rcases (show a = 3 ∨ a = 4 by omega) with h3 | h4
    · exact Or.inl (pdef.trans ((congrArg (fun i : ℕ => (2 : ℕ) ^ i) h3).trans (by decide)))
    · exact Or.inr (pdef.trans ((congrArg (fun i : ℕ => (2 : ℕ) ^ i) h4).trans (by decide)))
  have bt : B = 16 ∨ B = 64 ∨ B = 256 := by
    have h : t < 5 := by
      by_contra big
      have high : 1024 ≤ 4 ^ t :=
        Nat.pow_le_pow_right (by decide : 0 < 4) (show 5 ≤ t by omega)
      have upper := Nat.le_mul_of_pos_left B (show 0 < f by omega)
      rcases pa with rfl | rfl <;> omega
    rcases (show t = 2 ∨ t = 3 ∨ t = 4 by omega) with h2 | h3 | h4
    · exact Or.inl (bdef.trans ((congrArg (fun i : ℕ => (4 : ℕ) ^ i) h2).trans (by decide)))
    · exact Or.inr (Or.inl (bdef.trans ((congrArg (fun i : ℕ => (4 : ℕ) ^ i) h3).trans (by decide))))
    · exact Or.inr (Or.inr (bdef.trans ((congrArg (fun i : ℕ => (4 : ℕ) ^ i) h4).trans (by decide))))
  rcases pa with rfl | rfl <;> rcases hf with rfl | rfl <;> omega

/-- An exact signed carry comparison, including all u,v with no
assumption on their relative sizes or coprimality. -/
theorem carryZero {P J f u v : ℕ} (lo : 8 ≤ P) (hu : 0 < u) (hv : 0 < v)
    (table : J < P + f ∧ (J + f ≤ P + 1 ∨
      (P = 8 ∧ J = 10 ∧ f = 5) ∨ (P = 16 ∧ J = 20 ∧ f = 5)))
    (eq : P * (u * v) + u + f = P * J + v) : u * v = J := by
  have east := Nat.le_mul_of_pos_left v hu
  have north := Nat.le_mul_of_pos_right u hv
  rcases Nat.lt_trichotomy (u * v) J with lt | e | gt
  · have step := Nat.mul_le_mul_left P (show u * v + 1 ≤ J by omega)
    rw [Nat.mul_add, Nat.mul_one] at step
    have cases' : (P = 8 ∧ J = 10 ∧ f = 5) ∨
        (P = 16 ∧ J = 20 ∧ f = 5) := by omega
    have lone : u * v + 1 = J := by
      by_contra h
      have two := Nat.mul_le_mul_left P (show u * v + 2 ≤ J by omega)
      rw [Nat.mul_add] at two
      omega
    rw [← lone, Nat.mul_add, Nat.mul_one] at eq
    by_cases one : v = 1
    · rw [one, Nat.mul_one] at lone
      omega
    · have ge := Nat.mul_le_mul_left u (show 2 ≤ v by omega)
      omega
  · exact e
  · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show J + 1 ≤ u * v by omega)
    rw [hw, Nat.mul_add, Nat.mul_add, Nat.mul_one] at eq
    have step := Nat.le_mul_of_pos_left w (show 0 < P by omega)
    omega

/-- When P=4 the complete allowed list is 59,251; 299 was excluded. -/
theorem tiny {n t f : ℕ} (ht : 2 ≤ t) (hf : f = 1 ∨ f = 5)
    (shape : n + 1 = 4 * (f * (4 ^ t - 1))) (cap : f * 4 ^ t < 27 * 4)
    (avoid : f = 5 → 4 ^ t ≠ 16) : n.Prime := by
  have h : t < 4 := by
    by_contra big
    have high : 256 ≤ 4 ^ t :=
      Nat.pow_le_pow_right (by decide : 0 < 4) (show 4 ≤ t by omega)
    have upper := Nat.le_mul_of_pos_left (4 ^ t) (show 0 < f by omega)
    omega
  have cases' : 4 ^ t = 16 ∨ 4 ^ t = 64 := by
    rcases (show t = 2 ∨ t = 3 by omega) with h2 | h3
    · exact Or.inl ((congrArg (fun i : ℕ => (4 : ℕ) ^ i) h2).trans (by decide))
    · exact Or.inr ((congrArg (fun i : ℕ => (4 : ℕ) ^ i) h3).trans (by decide))
  have good : n = 59 ∨ n = 251 := by
    rcases hf with rfl | rfl <;> omega
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro r hr hs
  have bound : Nat.sqrt n < 16 := Nat.sqrt_lt.mpr (by omega)
  have range : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨
      r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
  rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> rcases good with rfl | rfl <;> decide

/-- The two possible orders of magnitude of B and P. -/
theorem obstruction {a t f u v : ℕ} (lo : 8 ≤ 2 ^ a) (ht : 2 ≤ t)
    (hf : f = 1 ∨ f = 5) (hu : 0 < u) (hv : 0 < v)
    (cap : f * 4 ^ t < 27 * 2 ^ a)
    (avoid : f = 1 → 4 ^ t ≠ 2 * 2 ^ a)
    (eq : 2 ^ a * (u * v) + u + f = f * 4 ^ t + v) : False := by
  have dy : 4 ^ t = 2 ^ (2 * t) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_mul]
  by_cases small : 2 * t < a
  · have div := Nat.pow_dvd_pow 2 (show 2 * t + 1 ≤ a by omega)
    rw [Nat.pow_succ, ← dy] at div
    exact below (Nat.pow_le_pow_right (by decide : 0 < 4) ht) hf hu hv (by omega) div eq
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show a ≤ 2 * t by omega)
  have total : 4 ^ t = 2 ^ a * 2 ^ j := by rw [dy, hj, Nat.pow_add]
  have rel : 2 ^ a * (f * 2 ^ j) = f * 4 ^ t := by rw [total]; ring
  have cut : f * 2 ^ j < 27 := by
    by_contra bad
    have ge := Nat.mul_le_mul_left (2 ^ a) (show 27 ≤ f * 2 ^ j by omega)
    rw [rel] at ge
    omega
  have table := smallTable rfl rfl lo ht hf rel cut
  rw [← rel] at eq
  have eq' := carryZero lo hu hv table eq
  have diff : u + f = v := by
    rw [eq'] at eq
    omega
  obtain ⟨one, pair⟩ := noCarry hf hu diff eq'
  apply avoid one
  rw [one, Nat.one_mul] at eq'
  rw [total, ← eq', pair, Nat.mul_comm]

theorem noPair {a t f r s : ℕ} (lo : 8 ≤ 2 ^ a) (ht : 2 ≤ t)
    (hf : f = 1 ∨ f = 5) (hr : 1 < r) (hs : 1 < s)
    (shape : r * s + 1 = 2 ^ a * (f * (4 ^ t - 1)))
    (cap : f * 4 ^ t < 27 * 2 ^ a)
    (avoid : f = 1 → 4 ^ t ≠ 2 * 2 ^ a)
    (dr : 2 ^ a ∣ r + 1) (ds : 2 ^ a ∣ s - 1) : False := by
  obtain ⟨u, eu⟩ := dr
  obtain ⟨v, ev⟩ := ds
  have hu : 0 < u := by
    by_contra bad
    rw [show u = 0 by omega, Nat.mul_zero] at eu
    omega
  have hv : 0 < v := by
    by_contra bad
    rw [show v = 0 by omega, Nat.mul_zero] at ev
    omega
  have es : 2 ^ a * v + 1 = s := by omega
  have L : 2 ^ a * u * (2 ^ a * v + 1) = r * s + 1 + 2 ^ a * v := by
    rw [← eu, ← es]
    ring
  have R : r * s + 1 + 2 ^ a * f = 2 ^ a * (f * 4 ^ t) := by
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 4 ^ t from
      Nat.pow_pos (by decide : 0 < 4))
    rw [shape, hw, Nat.add_sub_cancel_left]
    ring
  apply obstruction lo ht hf hu hv cap avoid
  apply Nat.mul_left_cancel (show 0 < 2 ^ a by omega)
  calc
    _ = 2 ^ a * u * (2 ^ a * v + 1) + 2 ^ a * f := by ring
    _ = r * s + 1 + 2 ^ a * f + 2 ^ a * v := by rw [L, Nat.add_right_comm]
    _ = _ := by rw [R, Nat.mul_add]

/-- One free field X with a short, independently verifiable dyadic trace.
The second factor may be composite or equal to the first. -/
theorem certify {a t f n : ℕ} (ha : 2 ≤ a) (ht : 2 ≤ t)
    (hf : f = 1 ∨ f = 5)
    (shape : n + 1 = 2 ^ a * (f * (4 ^ t - 1)))
    (cap : f * 4 ^ t < 27 * 2 ^ a)
    (avoid : f = 1 → 4 ^ t ≠ 2 * 2 ^ a)
    (little : f = 5 → 2 ^ a = 4 → 4 ^ t ≠ 16)
    (x : ZMod n) (hit : FreeTrace.ladder x (a - 2) = 0) : n.Prime := by
  by_cases tinyP : 2 ^ a = 4
  · rw [tinyP] at shape cap
    exact tiny ht hf shape cap (fun he => little he tinyP)
  have large : 8 ≤ 2 ^ a := by
    have h : 3 ≤ a := by
      by_contra bad
      apply tinyP
      exact (congrArg (fun i : ℕ => (2 : ℕ) ^ i) (show a = 2 by omega)).trans (by decide)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h
  have total : 2 ^ a ∣ n + 1 := by rw [shape]; exact Nat.dvd_mul_right _ _
  have odd : 2 ∣ n + 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ a by omega)) total
  have positive : 1 < n := by
    have h := Nat.le_of_dvd (Nat.succ_pos n) total
    omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have oddp : 2 < p := by
    have h := hp.two_le
    by_contra bad
    rw [show p = 2 by omega] at hd
    omega
  let g := ZMod.castHom hd (ZMod p)
  have branch := FreeTrace.signs hp oddp (g x) (k := a - 2)
    (by rw [← FreeTrace.transfer, hit, map_zero])
  rw [Nat.sub_add_cancel ha] at branch
  obtain ⟨s, eq⟩ := hd
  by_cases one : s = 1
  · rwa [eq, one, Nat.mul_one]
  have hs : 1 < s := by
    by_contra bad
    rw [show s = 0 by omega, Nat.mul_zero] at eq
    omega
  rw [eq] at total shape
  apply False.elim
  rcases branch with left | right
  · rw [Nat.mul_comm p s] at shape
    refine noPair large ht hf hs hp.one_lt shape cap avoid ?_ left
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left left s)).mp
    rw [← Nat.add_assoc, ← Nat.add_one_mul, Nat.sub_add_cancel hp.pos]
    exact total
  · refine noPair large ht hf hp.one_lt hs shape cap avoid right ?_
    apply (Nat.dvd_add_right total).mp
    rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel (show 1 ≤ s by omega),
      ← Nat.add_one_mul]
    exact dvd_mul_of_dvd_left right s

/-- Omitting the first exclusion allows 7 * 17 via the free trace 11. -/
theorem badOne :
    119 + 1 = 2 ^ 3 * (1 * (4 ^ 2 - 1)) ∧ 4 ^ 2 < 27 * 2 ^ 3 ∧
      FreeTrace.ladder (11 : ZMod 119) 1 = 0 ∧ ¬ Nat.Prime 119 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have zero : (119 : ZMod 119) = 0 := by
      simpa only [Nat.cast_ofNat] using ZMod.natCast_self 119
    rw [FreeTrace.ladder, FreeTrace.ladder]
    linear_combination zero
  · intro hp
    have h := (Nat.dvd_prime hp).mp (show 7 ∣ 119 from ⟨17, rfl⟩)
    omega

/-- Omitting the second allows 13 * 23 with the length-zero ladder. -/
theorem badFive :
    299 + 1 = 2 ^ 2 * (5 * (4 ^ 2 - 1)) ∧ 5 * 4 ^ 2 < 27 * 2 ^ 2 ∧
      FreeTrace.ladder (0 : ZMod 299) 0 = 0 ∧ ¬ Nat.Prime 299 := by
  refine ⟨by decide, by decide, rfl, ?_⟩
  intro hp
  have h := (Nat.dvd_prime hp).mp (show 13 ∣ 299 from ⟨23, rfl⟩)
  omega

end BitRace.EF.FreeFold

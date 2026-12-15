import Init

/-!
# A single local factor from two linked traces of a squaring ladder

Use the positive lift y = n - z of minus z. A geometric sum isolates
one factor even for a nonsquarefree input; it is a proof term only.
The large-order step and all machine clocks are separate obligations.
-/

namespace BitRace.EF.SameFactor

def geom (y : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => geom y d * y + 1

theorem telescope {y : Nat} (hy : 1 ≤ y) (d : Nat) :
    (y - 1) * geom y d + 1 = y ^ d := by
  induction d with
  | zero => simp [geom]
  | succ d ih =>
    rw [geom, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_assoc,
      Nat.sub_add_cancel hy, Nat.pow_succ, ← ih, Nat.add_mul, Nat.one_mul]

theorem geom_mod {y p : Nat} (hy : 1 ≤ y) (h : p ∣ y - 1) (d : Nat) :
    geom y d % p = d % p := by
  have hr : y % p = 1 % p := by
    calc
      _ = (y - 1 + 1) % p := congrArg (fun u => u % p) (Nat.sub_add_cancel hy).symm
      _ = 1 % p := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.zero_add, Nat.mod_mod]
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [geom, Nat.add_mod, Nat.mul_mod, ih, hr, ← Nat.mul_mod, Nat.mul_one, ← Nat.add_mod]

/-- Isolate a factor without requiring the full drop y-1 to be a unit. -/
theorem isolate {n y d : Nat} (hy : 1 < y) (hyn : y < n)
    (hc : Nat.Coprime n d) (ht : n ∣ y ^ d - 1) :
    1 < Nat.gcd n (geom y d) ∧
      ∀ p : Nat, 1 < p → p ∣ Nat.gcd n (geom y d) → ¬ p ∣ y - 1 := by
  have hy1 : 1 ≤ y := Nat.le_of_lt hy
  rw [← telescope hy1, Nat.add_sub_cancel] at ht
  constructor
  · have pos := Nat.gcd_pos_of_pos_left (geom y d) (show 0 < n by omega)
    by_cases h : Nat.gcd n (geom y d) = 1
    · have hcop : Nat.Coprime n (geom y d) := h
      have hdiv := hcop.dvd_of_dvd_mul_right ht
      have hn : ¬ n ∣ y - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      exact False.elim (hn hdiv)
    · omega
  · intro p hp hd hi
    obtain ⟨hpn, hpg⟩ := Nat.dvd_gcd_iff.mp hd
    have hpd : p ∣ d := by
      apply Nat.dvd_of_mod_eq_zero
      rw [← geom_mod hy1 hi d]
      exact Nat.mod_eq_zero_of_dvd hpg
    exact Nat.not_coprime_of_dvd_of_dvd hp hpn hpd hc

/-- Prime-divisor elimination form, independent of the external prime API. -/
theorem minimal_factor {m : Nat} (hm : 1 < m) :
    ∃ p : Nat, 1 < p ∧ p ∣ m ∧ ∀ k : Nat, k ∣ p → k = 1 ∨ k = p := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∃ k : Nat, k ∣ m ∧ k ≠ 1 ∧ k ≠ m
    · obtain ⟨k, hk, hk1, hkm⟩ := h
      have h0 : 0 < m := by omega
      have hk0 := Nat.pos_of_dvd_of_pos hk h0
      have hle := Nat.le_of_dvd h0 hk
      obtain ⟨p, hp, hpk, hmin⟩ := ih k (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpk hk, hmin⟩
    · refine ⟨m, hm, Nat.dvd_refl _, ?_⟩
      intro k hk
      by_cases h₁ : k = 1
      · exact Or.inl h₁
      · by_cases h₂ : k = m
        · exact Or.inr h₂
        · exact False.elim (h ⟨k, hk, h₁, h₂⟩)

theorem even_sign {n z y k : Nat} (h : y + z = n) :
    y ^ (2 * k) % n = z ^ (2 * k) % n := by
  have h0 : n * y + z ^ 2 = n * z + y ^ 2 := by
    rw [← h, Nat.add_mul, Nat.add_mul, Nat.pow_two, Nat.pow_two, Nat.mul_comm z y]
    omega
  have hs := congrArg (fun a : Nat => a % n) h0
  change (n * y + z ^ 2) % n = (n * z + y ^ 2) % n at hs
  rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left] at hs
  rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mod (y ^ 2) k n, ← hs, ← Nat.pow_mod]

/-- The second reading is an actual power of the first one. -/
theorem cancel_reading {n z y d k : Nat} (h : y + z = n)
    (hunit : Nat.Coprime n z) (he : d + 1 = 2 * k)
    (hstep : z ^ (d + 1) % n = y) : n ∣ y ^ d - 1 := by
  have cy : Nat.Coprime n y := by
    apply Nat.gcd_eq_one_iff.mpr
    intro p hpn hpy
    have hpz : p ∣ z := by
      have hsub := Nat.dvd_sub hpn hpy
      rwa [← h, Nat.add_sub_cancel_left] at hsub
    exact Nat.gcd_eq_one_iff.mp hunit p hpn hpz
  have hr : y * y ^ d % n = y := by
    rw [Nat.mul_comm y, ← Nat.pow_succ, Nat.succ_eq_add_one, he, even_sign h, ← he, hstep]
  have hsub : n ∣ y * y ^ d - y := by
    have t : n ∣ y * y ^ d - (y * y ^ d) % n := Nat.dvd_sub_mod _
    rwa [hr] at t
  apply cy.dvd_of_dvd_mul_left
  rw [Nat.mul_sub, Nat.mul_one]
  exact hsub

/-- The factor is the same throughout. If n is composite, minimality forces
p to be a proper divisor; on a prime input it is allowed that p = n. -/
theorem same_factor {n z y d k : Nat} (h : y + z = n)
    (hz : 0 < z) (hy : 1 < y) (hunit : Nat.Coprime n z)
    (hd : d ∣ n - 1) (he : d + 1 = 2 * k)
    (hstep : z ^ (d + 1) % n = y) :
    ∃ p : Nat, 1 < p ∧ p ∣ n ∧ (∀ j : Nat, j ∣ p → j = 1 ∨ j = p) ∧
      (¬ p ∣ z + 1) ∧ (¬ p ∣ y - 1) ∧ p ∣ y ^ d - 1 := by
  have hc : Nat.Coprime n d := by
    apply Nat.gcd_eq_one_iff.mpr
    intro p hpn hpd
    have h1 := Nat.dvd_sub hpn (Nat.dvd_trans hpd hd)
    rw [show n - (n - 1) = 1 by omega] at h1
    exact Nat.eq_one_of_dvd_one h1
  have hpow := cancel_reading h hunit he hstep
  obtain ⟨hg, avoid⟩ := isolate hy (by omega) hc hpow
  obtain ⟨p, hp, hpg, hmin⟩ := minimal_factor hg
  have hpn := (Nat.dvd_gcd_iff.mp hpg).1
  have hdrop := avoid p hp hpg
  refine ⟨p, hp, hpn, hmin, ?_, hdrop, Nat.dvd_trans hpn hpow⟩
  intro hbad
  have t := Nat.dvd_sub hpn hbad
  rw [show n - (z + 1) = y - 1 by omega] at t
  exact hdrop t

/-- Two exact readouts on a single trajectory, at i and i+t. -/
theorem dyadic {n x z y i t : Nat} (hn : 1 < n) (hx : Nat.Coprime n x)
    (hfirst : x ^ (2 ^ i) % n = z) (hsecond : x ^ (2 ^ (i + t)) % n = y)
    (ht : 0 < t) (hd : 2 ^ t - 1 ∣ n - 1)
    (h : y + z = n) (hy : 1 < y) :
    ∃ p : Nat, 1 < p ∧ p ∣ n ∧ (∀ j : Nat, j ∣ p → j = 1 ∨ j = p) ∧
      (¬ p ∣ z + 1) ∧ (¬ p ∣ y - 1) ∧ p ∣ y ^ (2 ^ t - 1) - 1 := by
  have hu : Nat.Coprime n z := by
    change Nat.gcd n z = 1
    rw [← hfirst, Nat.gcd_comm, ← Nat.gcd_rec]
    exact Nat.gcd_pow_right_of_gcd_eq_one hx
  have hz : 0 < z := by
    by_cases hz0 : z = 0
    · have h1 := hu.gcd_eq_one
      rw [hz0, Nat.gcd_zero_right] at h1
      exact False.elim (Nat.ne_of_gt hn h1)
    · omega
  have hpow : 2 ^ t - 1 + 1 = 2 ^ t := Nat.sub_add_cancel (Nat.two_pow_pos t)
  have he : 2 ^ t - 1 + 1 = 2 * 2 ^ (t - 1) := by
    rw [hpow, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel ht]
  have hs : z ^ (2 ^ t - 1 + 1) % n = y := by
    rw [hpow, ← hfirst, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_add, hsecond]
  exact same_factor h hz hy hu hd he hs

end BitRace.EF.SameFactor

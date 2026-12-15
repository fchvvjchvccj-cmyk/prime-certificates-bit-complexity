import BitRace.EF.SameFactor

/-!
# Joint support without squarefreeness

A single nonzero residue c identifies one local prime for every linked
drop. Its multipliers and the geometric sums are only proof witnesses.
The construction needs no factorization of n at verification time.
-/

namespace BitRace.EF.JointSupport

/-- Every multiplier killing c modulo n is divisible by one common prime.
The prime is taken from n / gcd n c, not merely from n. -/
theorem annihilator {n c : Nat} (hn : 0 < n) (hc : ¬ n ∣ c) :
    ∃ p : Nat, 1 < p ∧ p ∣ n ∧ (∀ k : Nat, k ∣ p → k = 1 ∨ k = p) ∧
      ∀ v : Nat, n ∣ c * v → p ∣ v := by
  let g := Nat.gcd n c
  let m := n / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c hn
  have hm0 : 0 < m := Nat.div_gcd_pos_of_pos_left c hn
  have hng : g * m = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n c)
  have hcg : g * (c / g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right n c)
  have hm : 1 < m := by
    by_cases h : m = 1
    · have hd : g ∣ c := Nat.gcd_dvd_right n c
      rw [h, Nat.mul_one] at hng
      rw [hng] at hd
      exact False.elim (hc hd)
    · omega
  obtain ⟨p, hp, hpm, hmin⟩ := SameFactor.minimal_factor hm
  have hmn : m ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n c)
  refine ⟨p, hp, Nat.dvd_trans hpm hmn, hmin, ?_⟩
  intro v hv
  have hred : m ∣ c / g * v := by
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    rw [hng, ← Nat.mul_assoc, hcg]
    exact hv
  have hcop : Nat.Coprime m (c / g) := Nat.coprime_div_gcd_div_gcd hg
  exact Nat.dvd_trans hpm (hcop.dvd_of_dvd_mul_left hred)

/-- A link only has to be an equality of residues. -/
theorem geom_killed {n c y d : Nat} (hy : 1 ≤ y) (ht : n ∣ y ^ d - 1)
    (hlink : ∃ w : Nat, c % n = ((y - 1) * w) % n) :
    n ∣ c * SameFactor.geom y d := by
  rw [← SameFactor.telescope hy, Nat.add_sub_cancel] at ht
  obtain ⟨w, hw⟩ := hlink
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mul_mod c, hw, ← Nat.mul_mod, Nat.mul_right_comm (y - 1) w]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd ht w)

/-- One prime simultaneously avoids every linked drop. The exponent may
vary across the family, but each must be coprime to n. -/
theorem all_at_one {n c : Nat} (hn : 0 < n) (hc : ¬ n ∣ c) :
    ∃ p : Nat, 1 < p ∧ p ∣ n ∧ (∀ k : Nat, k ∣ p → k = 1 ∨ k = p) ∧
      ∀ y d : Nat, 1 ≤ y → Nat.Coprime n d → n ∣ y ^ d - 1 →
        (∃ w : Nat, c % n = ((y - 1) * w) % n) → ¬ p ∣ y - 1 := by
  obtain ⟨p, hp, hpn, hmin, kill⟩ := annihilator hn hc
  refine ⟨p, hp, hpn, hmin, ?_⟩
  intro y d hy hcop ht hlink hbad
  have hpg := kill _ (geom_killed hy ht hlink)
  have hpd : p ∣ d := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← SameFactor.geom_mod hy hbad d]
    exact Nat.mod_eq_zero_of_dvd hpg
  exact Nat.not_coprime_of_dvd_of_dvd hp hpn hpd hcop

/-- The joint test on two drops is exact under the order hypotheses. -/
theorem pair_iff {n x y d e : Nat} (hn : 0 < n) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hcd : Nat.Coprime n d) (hce : Nat.Coprime n e)
    (hrx : n ∣ x ^ d - 1) (hry : n ∣ y ^ e - 1) :
    (¬ n ∣ (x - 1) * (y - 1)) ↔
      ∃ p : Nat, 1 < p ∧ p ∣ n ∧ (∀ k : Nat, k ∣ p → k = 1 ∨ k = p) ∧
        (¬ p ∣ x - 1) ∧ (¬ p ∣ y - 1) := by
  constructor
  · intro h
    obtain ⟨p, hp, hpn, hmin, keep⟩ := all_at_one hn h
    refine ⟨p, hp, hpn, hmin, keep x d hx hcd hrx ⟨y - 1, rfl⟩, ?_⟩
    exact keep y e hy hce hry ⟨x - 1, by rw [Nat.mul_comm (y - 1)]⟩
  · intro h hbad
    obtain ⟨p, _, hpn, hmin, hpx, hpy⟩ := h
    have pc : Nat.Coprime p (x - 1) := by
      apply Nat.gcd_eq_one_iff.mpr
      intro k hkp hkx
      cases hmin k hkp with
      | inl h => exact h
      | inr h =>
        rw [h] at hkx
        exact False.elim (hpx hkx)
    exact hpy (pc.dvd_of_dvd_mul_left (Nat.dvd_trans hpn hbad))

end BitRace.EF.JointSupport

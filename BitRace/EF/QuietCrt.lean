import BitRace.EF.SignedPeriod

/-!
# Isolating a requested prime from an existential order extraction

The auxiliary factor r is used only in the proof.  No machine is asked
to compute q, r, or the synthetic modulus q * r.  Transfer consumes the
integer conclusion of an extraction on that modulus; it does not supply
the trace or the Chinese remainder witness.
-/

namespace BitRace.EF.QuietCrt

open BitRace.EF.SignedPeriod

theorem prime_coprime {q r : Nat} (hp : PrimeByDivisors q) (hn : ¬ q ∣ r) :
    Nat.Coprime q r := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hd h
  rcases hp.2 d hd with e | e
  · exact e
  · rw [e] at h
    exact False.elim (hn h)

/-- Lift the negative inverse without invoking any field API. -/
theorem odd_inverse {q : Nat} (h2 : ¬ 2 ∣ q) (h3 : ¬ 3 ∣ q) (e : Nat) :
    ∃ w : Nat, 2 * 3 ^ e ∣ q * w + 1 := by
  have hs : ∃ s : Nat, 3 ∣ q * s + 1 := by
    have hu := Nat.mod_lt q (by decide : 0 < 3)
    have hd := Nat.mod_add_div q 3
    have h0 : q % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    have hr : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hr with hr | hr
    · exact ⟨2, 1 + 2 * (q / 3), by omega⟩
    · exact ⟨1, 1 + q / 3, by rw [Nat.mul_one]; omega⟩
  obtain ⟨s, hs3⟩ := hs
  induction e with
  | zero =>
    refine ⟨1, ?_⟩
    rw [Nat.pow_zero, Nat.mul_one, Nat.mul_one]
    omega
  | succ e ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w * (q * s + 1) + s, ?_⟩
    have h := Nat.mul_dvd_mul hw hs3
    rw [Nat.pow_succ, ← Nat.mul_assoc 2,
      Nat.mul_add q (w * (q * s + 1)) s, ← Nat.mul_assoc q w, Nat.add_assoc]
    rw [Nat.add_mul (q * w) 1, Nat.one_mul] at h
    exact h

theorem signed_cofactor {q r m : Nat} (hr : 1 < r)
    (hqr : m ∣ q * r + 1) (hs : Signed m r) : Signed m q := by
  rcases hs with h | h
  · have hj := Nat.dvd_mul_left_of_dvd h q
    have hz : q * r + 1 = q * (r - 1) + (q + 1) := by
      have hx := Nat.mul_le_mul_left q (show 1 ≤ r by omega)
      rw [Nat.mul_one] at hx
      rw [Nat.mul_sub, Nat.mul_one]
      omega
    rw [hz] at hqr
    exact Or.inr ((Nat.dvd_add_iff_right hj).mpr hqr)
  · have hj := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd h q) hqr
    rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_add_left] at hj
    exact Or.inl hj

/-- Every proper divisor of an odd positive r lies at most at r / 3. -/
theorem proper_bound {r m s : Nat} (hro : ¬ 2 ∣ r) (hru : r ≤ 4 * m - 3)
    (hs : s ∣ r) (hne : s ≠ r) : s ≤ r / 3 ∧ s < 2 * m - 1 := by
  have hu : s * 3 ≤ r := by
    obtain ⟨v, hv⟩ := hs
    have hv0 : ¬ 2 ∣ v := by
      intro h
      apply hro
      rw [hv]
      exact Nat.dvd_mul_left_of_dvd h s
    have hv1 : v ≠ 1 := by
      intro h
      rw [h, Nat.mul_one] at hv
      exact hne hv.symm
    rw [hv]
    exact Nat.mul_le_mul_left s (by omega)
  exact ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr hu, by omega⟩

def Quiet (m q r : Nat) : Prop :=
  1 < r ∧ ¬ 2 ∣ r ∧ r ≤ 4 * m - 3 ∧ Nat.Coprime q r ∧ m ∣ q * r + 1 ∧
    ∀ s : Nat, 1 < s → s ∣ r → ¬ Signed m s

/-- Reduce an odd representative modulo 2m.  A single carry by 2m
is sufficient if that representative has the unwanted factor q. -/
theorem isolate {m q : Nat} (hp : PrimeByDivisors q)
    (hm : 0 < m) (hmo : ¬ 2 ∣ m) (hbad : ¬ Signed m q)
    (inv : ∃ w : Nat, 2 * m ∣ q * w + 1) : ∃ r : Nat, Quiet m q r := by
  obtain ⟨w, hw⟩ := inv
  let z := w % (2 * m)
  have hzu : z < 2 * m := Nat.mod_lt _ (by omega)
  have hz : 2 * m ∣ q * z + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    unfold z
    rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hw
  have getOdd : ∀ r : Nat, 2 * m ∣ q * r + 1 → ¬ 2 ∣ r := by
    intro r ht h
    have hx := Nat.dvd_trans (Nat.dvd_mul_right 2 m) ht
    have ho := (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd h q)).mpr hx
    exact (by decide : ¬ (2 : Nat) ∣ 1) ho
  have hzo := getOdd z hz
  have hzm := Nat.dvd_trans (Nat.dvd_mul_left m 2) hz
  have hzl : 1 < z := by
    by_cases he : z = 1
    · rw [he, Nat.mul_one] at hzm
      exact False.elim (hbad (Or.inr hzm))
    omega
  have hnz : ¬ Signed m z := fun h => hbad (signed_cofactor hzl hzm h)
  have hcap : z ≤ 2 * m - 3 := by
    have hne : z + 1 ≠ 2 * m := by
      intro he
      exact hnz (Or.inr (by rw [he]; exact Nat.dvd_mul_left m 2))
    omega
  have hcand : ∃ r : Nat, 1 < r ∧ r ≤ 4 * m - 3 ∧ 2 * m ∣ q * r + 1 ∧ ¬ q ∣ r := by
    by_cases hqz : q ∣ z
    · refine ⟨z + 2 * m, by omega, by omega, ?_, ?_⟩
      · rw [Nat.mul_add, Nat.add_right_comm (q * z) (q * (2 * m)) 1]
        exact Nat.dvd_add hz (Nat.dvd_mul_left (2 * m) q)
      · intro h
        have hq := (Nat.dvd_add_iff_right hqz).mpr h
        have h1 := (Nat.dvd_add_iff_right (Nat.dvd_mul_right q z)).mpr (Nat.dvd_trans hq hz)
        exact Nat.ne_of_gt hp.1 (Nat.eq_one_of_dvd_one h1)
    · exact ⟨z, hzl, by omega, hz, hqz⟩
  obtain ⟨r, hrl, hru, hr, hqr⟩ := hcand
  have hro := getOdd r hr
  have hrm := Nat.dvd_trans (Nat.dvd_mul_left m 2) hr
  refine ⟨r, hrl, hro, hru, prime_coprime hp hqr, hrm, ?_⟩
  intro s hs hsr hsg
  by_cases he : s = r
  · rw [he] at hsg
    exact hbad (signed_cofactor hrl hrm hsg)
  have hso : ¬ 2 ∣ s := fun h => hro (Nat.dvd_trans h hsr)
  exact Nat.not_le_of_gt (proper_bound hro hru hsr he).2 (signed_floor hs hso hmo hsg)

/-- A surviving ternary drop is already the full local order. -/
theorem full_level {e E : Nat} (ht : E ∣ 3 ^ (e + 1)) (hd : ¬ E ∣ 3 ^ e) :
    E = 3 ^ (e + 1) := by
  obtain ⟨u, hu⟩ := ht
  by_cases hx : 3 ∣ u
  · obtain ⟨v, hv⟩ := hx
    have ht : 3 ^ e * 3 = E * v * 3 := by
      rw [← Nat.pow_succ, hu, hv, Nat.mul_comm 3 v, Nat.mul_assoc E v]
    exact False.elim (hd ⟨v, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) ht⟩)
  have hp : PrimeByDivisors 3 := by
    refine ⟨by decide, ?_⟩
    intro d h
    have hlo := Nat.pos_of_dvd_of_pos h (by decide)
    have hhi := Nat.le_of_dvd (by decide) h
    have h2 : d ≠ 2 := by
      intro he
      rw [he] at h
      exact (by decide : ¬ (2 : Nat) ∣ 3) h
    omega
  have hc := (prime_coprime hp hx).pow_left (e + 1)
  have hdv : u ∣ 3 ^ (e + 1) := ⟨E, hu.trans (Nat.mul_comm E u)⟩
  have h1 := Nat.gcd_eq_one_iff.mp hc u hdv (Nat.dvd_refl u)
  rw [h1, Nat.mul_one] at hu
  exact hu.symm

/-- The exact integer return contract of a singleton-list trace extraction
on q*r suffices.  The existentially returned p cannot come from r. -/
theorem transfer {q e : Nat} (hp : PrimeByDivisors q) (h2 : ¬ 2 ∣ q) (h3 : ¬ 3 ∣ q)
    (lift : ∀ r : Nat, 1 < r → ¬ 2 ∣ r → Nat.Coprime q r → 3 ^ (e + 1) ∣ q * r + 1 →
      ∃ p E : Nat, PrimeByDivisors p ∧ p ∣ q * r ∧ E ∣ 3 ^ (e + 1) ∧
        Signed E p ∧ ¬ E ∣ 3 ^ e) :
    Signed (3 ^ (e + 1)) q := by
  apply Classical.byContradiction
  intro hbad
  have hmo : ¬ 2 ∣ 3 ^ (e + 1) := by
    intro h
    have h0 := Nat.mod_eq_zero_of_dvd h
    rw [Nat.pow_mod, show 3 % 2 = 1 by decide, Nat.one_pow] at h0
    omega
  obtain ⟨r, hrl, hro, _, hco, hrm, hquiet⟩ :=
    isolate hp (Nat.one_le_pow _ 3 (by decide)) hmo hbad (odd_inverse h2 h3 (e + 1))
  obtain ⟨p, E, hpp, hpd, hE, hs, hdrop⟩ := lift r hrl hro hco hrm
  rw [full_level hE hdrop] at hs
  have hpr : ¬ p ∣ r := fun h => hquiet p hpp.1 h hs
  have hpq := (prime_coprime hpp hpr).dvd_of_dvd_mul_right hpd
  rcases hp.2 p hpq with he | he
  · exact Nat.ne_of_gt hpp.1 he
  · rw [he] at hs
    exact hbad hs

end BitRace.EF.QuietCrt

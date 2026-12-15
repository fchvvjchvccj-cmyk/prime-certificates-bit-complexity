import CubicTernary

/-! 用多个非整除条件得到精确的最坏阶。 -/
namespace BitRace.CubicGate.Actual.Parts
variable {m g d r : ℕ}

theorem obstruction (dm : d ∣ m) (gm : g ∣ m) (mp : 0 < m) (bad : ¬ d ∣ g) :
    ∃ r : ℕ, r.Prime ∧ r ∣ m/g ∧ r^(g.factorization r+1) ∣ d := by
  have dp := Nat.pos_of_dvd_of_pos dm mp
  have gp := Nat.pos_of_dvd_of_pos gm mp
  have neg : ¬ d.factorization ≤ g.factorization :=
    fun le => bad ((Nat.factorization_le_iff_dvd dp.ne' gp.ne').mp le)
  obtain ⟨p,hp⟩ := not_forall.mp (show ¬ ∀ p, d.factorization p ≤ g.factorization p from neg)
  have pr : p.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime d h] at hp
    omega
  have l := (Nat.factorization_le_iff_dvd dp.ne' mp.ne').mpr dm p
  have dv : p ∣ m/g := by
    by_contra miss
    have z := Nat.factorization_eq_zero_of_not_dvd miss
    rw [Nat.factorization_div gm,Finsupp.tsub_apply] at z
    omega
  exact ⟨p,pr,dv,dvd_trans (pow_dvd_pow _ (by omega : g.factorization p+1≤d.factorization p))
    (Nat.ordProj_dvd _ _)⟩

theorem attainable (gm : g ∣ m) (mp : 0 < m) (pr : r.Prime) (dv : r ∣ m/g) :
    r^(g.factorization r+1) ∣ m ∧ ¬ r^(g.factorization r+1) ∣ g := by
  have gp := Nat.pos_of_dvd_of_pos gm mp
  have rp := pr.pos
  have h : 0 < m/g := Nat.div_pos (Nat.le_of_dvd mp gm) gp
  have b := (Nat.factorization_le_iff_dvd pr.ne_zero h.ne').mpr dv r
  rw [Nat.factorization_div gm,Finsupp.tsub_apply,pr.factorization_self] at b
  refine ⟨dvd_trans (pow_dvd_pow _ (by omega : g.factorization r+1 ≤ m.factorization r))
    (Nat.ordProj_dvd _ _),?_⟩
  intro l
  have t := (Nat.factorization_le_iff_dvd (by positivity : r^(g.factorization r+1) ≠ 0)
    gp.ne').mpr l r
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,pr.factorization_self] at t
  omega


theorem saturated {K : ℕ} (mp : m ≠ 0) (gp : g ≠ 0) (p : r.Prime)
    (lim : m.factorization r ≤ K) :
    (Nat.gcd m (g^K)).factorization r = if r ∣ g then m.factorization r else 0 := by
  rw [Nat.factorization_gcd mp (by positivity),Finsupp.inf_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul]
  split
  · next h =>
      have l := (Nat.factorization_le_iff_dvd p.ne_zero gp).mpr h r
      rw [p.factorization_self] at l
      exact min_eq_left (lim.trans (Nat.le_mul_of_pos_right _ l))
  · next h => simp [Nat.factorization_eq_zero_of_not_dvd h]

theorem prune {i j : ℕ} (dm : d ∣ m) :
    d ∣ Nat.gcd m (i-j) ↔ d ∣ i-j :=
  ⟨fun h => dvd_trans h (Nat.gcd_dvd_right _ _),Nat.dvd_gcd dm⟩

end BitRace.CubicGate.Actual.Parts

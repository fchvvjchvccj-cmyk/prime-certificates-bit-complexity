import CubicActual

/-! 三个辅助群的覆盖限制。互除分类参照 INTEGERS 21 (2021) 的引理五。 -/
namespace BitRace.CubicGate.Actual.Parts
variable {n r s : ℕ}

theorem unitSide (x : ℕ) : phi x ≡ 1 [MOD x] := by
  simp [phi]

theorem nextOne (hr : 1<r) (h : r ≡ 1 [MOD n]) : n+1≤r := by
  have d := (Nat.modEq_iff_dvd' hr.le).mp h.symm
  have := Nat.le_of_dvd (by omega : 0<r-1) d
  omega

theorem full (hr : 1<r) (dv : r ∣ phi n) (h : r ≡ 1 [MOD n]) : r=phi n := by
  obtain ⟨s,e⟩ := dv
  have hs : s ≡ 1 [MOD n] := by
    apply Nat.ModEq.trans _ (unitSide n)
    rw [e]
    simpa using h.symm.mul_right s
  rcases lt_trichotomy s 1 with l|l|l
  · have : s=0 := by omega
    rw [this,mul_zero,phi] at e
    omega
  · rwa [l,mul_one,eq_comm] at e
  have b := Nat.mul_le_mul (nextOne hr h) (nextOne l hs)
  unfold phi at e
  nlinarith

theorem minus (hn : 5≤n) (dv : r ∣ phi n) (h : n ∣ r+1) : False := by
  obtain ⟨s,e⟩ := dv
  have a := Nat.modEq_zero_iff_dvd.mpr h
  have b : n ∣ s+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have v := unitSide n
    rw [e] at v
    apply Nat.ModEq.trans (v.symm.add_left s)
    simpa [add_mul,add_comm] using a.mul_right s
  have rr := Nat.le_of_dvd (by omega : 0<r+1) h
  have ss := Nat.le_of_dvd (by omega : 0<s+1) b
  have lim (x : ℕ) (y : ℕ) (d : n ∣ x+1) (ge : n≤y+1) (eq : phi n=x*y) :
      x+1=n := by
    obtain ⟨a,ea⟩ := d
    have u : a≤1 := by
      by_contra! big
      have g : 2*n≤x+1 := by nlinarith
      unfold phi at eq
      nlinarith [Nat.mul_le_mul (show 2*n-1≤x by omega) (show n-1≤y by omega)]
    have : a=1 := by
      by_contra ne
      have : a=0 := by omega
      rw [this,mul_zero] at ea
      omega
    rw [ea,this,mul_one]
  have i := lim r s h ss e
  have j := lim s r b rr (by rw [e,mul_comm])
  unfold phi at e
  nlinarith

theorem flip (e : phi n=r*s) (dv : n ∣ phi r) : n ∣ phi s := by
  have h : r*s ≡ 1 [MOD n] := by rw [← e]; exact unitSide n
  have t : phi s * r^2 ≡ phi r [MOD n] := by
    rw [show phi s * r^2=(r*s)^2+r*(r*s)+r^2 by unfold phi; ring]
    apply Nat.ModEq.trans (((h.pow 2).add (h.mul_left r)).add_right (r^2))
    exact (show 1^2+r*1+r^2=phi r by unfold phi; ring) ▸ Nat.ModEq.refl _
  have cp : n.Coprime r := (cop (show r ∣ phi n from ⟨s,e⟩))
  exact (cp.pow_right 2).dvd_of_dvd_mul_right
    (Nat.modEq_zero_iff_dvd.mp (t.trans (Nat.modEq_zero_iff_dvd.mpr dv)))

theorem jump (hn : 0<n) (lt : n≤r) (dv : r ∣ phi n) (back : n ∣ phi r) :
    n^2+r^2+n+r+1=5*n*r := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    by_cases base : n=1
    · subst n
      have d : r ∣ 3 := dv
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp d with e|e <;> subst r <;> decide
    have big : 1<n := by omega
    have gap : n+2≤r := by
      by_contra! miss
      rcases (show r=n ∨ r=n+1 by omega) with e|e
      · subst r
        have h := cop dv
        rw [Nat.coprime_self] at h
        contradiction
      · subst r
        have h : n+1 ∣ 1 := by
          have f : n+1 ∣ n*(n+1) := dvd_mul_left _ _
          rw [show phi n=n*(n+1)+1 by unfold phi; ring] at dv
          exact (Nat.dvd_add_right f).mp dv
        have := Nat.le_of_dvd (by decide : 0<1) h
        omega
    obtain ⟨s,e⟩ := dv
    have sp : 0<s := Nat.pos_of_mul_pos_left (by rw [←e]; unfold phi; omega : 0<r*s)
    have sl : s<n := by
      by_contra! he
      have := Nat.mul_le_mul gap he
      unfold phi at e
      nlinarith
    have j := ih s sl sp sl.le (flip e back) (show s ∣ phi n from ⟨r,by rw [e,mul_comm]⟩)
    have t : s+r+1=5*n := by
      apply Nat.eq_of_mul_eq_mul_left sp
      unfold phi at e
      nlinarith
    unfold phi at e
    nlinarith [congrArg (fun u => r*u) t]

end BitRace.CubicGate.Actual.Parts

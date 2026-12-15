import RaceHexMass

/-! 只知联合阶下界时的无格终检。只需在最小素因子上成立。 -/
namespace BitRace.Hex
variable {n p D : ℕ}

theorem smallOrder (gt : 1<p) (sq : p^2≤n) (per : n^6 ≡ 1 [MOD D])
    (orb : InSix n D p) : D<p*n := by
  have l : p<n := by nlinarith
  have b (a : ℕ) (u : 1<a) (v : a≤p*n) (r : a ≡ 1 [MOD D]) : D<p*n := by
    have t := Nat.le_of_dvd (by omega : 0<a-1) ((Nat.modEq_iff_dvd' u.le).mp r.symm)
    omega
  have t : p^3≤p*n := by nlinarith [Nat.mul_le_mul_left p sq]
  obtain ⟨j,h,e⟩ := orb
  interval_cases j
  · rw [pow_zero] at e;exact b p gt (by nlinarith) e
  · rw [pow_one] at e
    have z := Nat.le_of_dvd (by omega : 0<n-p) ((Nat.modEq_iff_dvd' l.le).mp e)
    nlinarith [Nat.sub_le n p]
  · exact b _ (by exact Nat.one_lt_pow (by decide : (3:ℕ)≠0) gt) t
      ((e.pow 3).trans (by rw [←pow_mul];exact per))
  · exact b (p^2) (by nlinarith) (by nlinarith) ((e.pow 2).trans (by rw [←pow_mul];exact per))
  · exact b _ (Nat.one_lt_pow (by decide : (3:ℕ)≠0) gt) t
      ((e.pow 3).trans (by rw [←pow_mul,show 4*3=6*2 by decide,pow_mul];simpa using per.pow 2))
  · exact b (p*n) (by nlinarith) le_rfl
      ((e.mul_right n).trans (by rw [←pow_succ];exact per))

theorem unknown (hn : 1<n)
    (actual : ∃ d, n^3≤d^2 ∧ n^6 ≡ 1 [MOD d] ∧ InSix n d n.minFac) : n.Prime := by
  by_contra bad
  obtain ⟨d,h,u,w⟩ := actual
  have l := Nat.minFac_sq_le_self (by omega) bad
  have g := smallOrder (Nat.minFac_prime hn.ne').one_lt l u w
  have z : (n.minFac*n)^2≤n^3 := by
    rw [mul_pow,show n^3=n*n^2 by ring]
    exact Nat.mul_le_mul_right _ l
  nlinarith

theorem sharp (hp : 1<p) :
    (p^2)^6 ≡ 1 [MOD p^3-1] ∧ InSix (p^2) (p^3-1) p := by
  have e : p^3 ≡ 1 [MOD p^3-1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_lt_pow (by decide : (3:ℕ)≠0) hp).le).mpr (dvd_refl _)).symm
  constructor
  · rw [show (p^2)^6=(p^3)^4 by ring];simpa using e.pow 4
  · exact ⟨2,by decide,by rw [show (p^2)^2=p*p^3 by ring];simpa using (e.mul_left p).symm⟩

end BitRace.Hex

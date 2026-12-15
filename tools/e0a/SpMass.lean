import SpLabel
namespace BitRace.Sp

theorem fourth {A v o : ℕ} (a : 0<A) (b : 0<v) (dv : o ∣ A*v^4)
    (miss : ¬o ∣ A*v^3) (base : A ∣ o) :
    ∃ l : ℕ, l.Prime ∧ l ∣ v ∧ A*l^4 ∣ o ∧
      A.factorization l+3*v.factorization l<o.factorization l := by
  have nz : o≠0 := (Nat.pos_of_dvd_of_pos dv (by positivity)).ne'
  have h := mt (Nat.factorization_le_iff_dvd nz (by positivity : A*v^3≠0)).mp miss
  change ¬∀ p, o.factorization p≤(A*v^3).factorization p at h
  push Not at h
  obtain ⟨p,hp⟩ := h
  have pp : Nat.Prime p := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_prime o bad] at hp
    omega
  have ub := (Nat.factorization_le_iff_dvd nz (by positivity)).mpr dv p
  rw [Nat.factorization_mul a.ne' (by positivity),Nat.factorization_pow] at hp ub
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hp ub
  have d : p ∣ v := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_dvd bad] at hp ub
    omega
  refine ⟨p,pp,d,?_,hp⟩
  have pv := pp.pos
  apply (Nat.factorization_le_iff_dvd (by positivity) nz).mp
  intro q
  rw [Nat.factorization_mul a.ne' (by positivity),Nat.factorization_pow]
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,pp.factorization,Finsupp.single_apply]
  by_cases eq : p=q
  · subst q
    simp
    omega
  simp [eq]
  exact (Nat.factorization_le_iff_dvd a.ne' nz).mpr base q

theorem frequency {R : Type*} [Monoid R] (x : R) {j e : ℕ}
    (o : orderOf x=j) (u : 0<e) (v : e^2≤j) : e≤orderOf (x^e) := by
  have r : orderOf (x^e) * e ≥ j := by
    rw [orderOf_pow' x u.ne',o]
    have t := Nat.gcd_dvd_left j e
    exact le_trans (Nat.div_mul_cancel t).ge (Nat.mul_le_mul_left _ (Nat.le_of_dvd u (Nat.gcd_dvd_right j e)))
  nlinarith

theorem mixed (k a b i j u v w r s t : ℕ)
    (au : a*i+u=k*r) (av : a*j+v=k*s) (aw : a*(i+j)+w=k*t) :
    u+v+k*t=w+k*(r+s) ∧ b*(u+v)+b*k*t=b*w+b*k*(r+s) := by
  have h : u+v+k*t=w+k*(r+s) := by nlinarith
  exact ⟨h,by nlinarith [congrArg (b*·) h]⟩
end BitRace.Sp

import ShiftTags
namespace BitRace.Sq

theorem extract {a b x : ℕ} (h : a*b=x^2) (c : a.Coprime b) :
    ∃ y, a=y^2 := by
  by_cases z : a=0
  · exact ⟨0,by simp [z]⟩
  let g := a.gcd x
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  let i := a/g
  let j := x/g
  have iv : g*i=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a x)
  have jv : g*j=x := Nat.mul_div_cancel' (Nat.gcd_dvd_right a x)
  have cp : i.Coprime j := Nat.coprime_div_gcd_div_gcd gp
  have v : i*b=g*j^2 := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [←mul_assoc,iv,h,←jv];ring
  obtain ⟨u,hu⟩ := (cp.pow_right 2).dvd_of_dvd_mul_right
    (show i ∣ g*j^2 by rw [←v];exact dvd_mul_right _ _)
  have ip : 0 < i := by by_contra! no;rw [Nat.eq_zero_of_le_zero no,mul_zero] at iv;omega
  have w : b=u*j^2 := Nat.eq_of_mul_eq_mul_left ip (by rw [v,hu,mul_assoc])
  have r := Nat.eq_one_of_dvd_one (show u ∣ 1 by rw [←c.gcd_eq_one];exact Nat.dvd_gcd (show u ∣ a by rw [←iv,hu];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (show u ∣ b by rw [w];exact dvd_mul_right _ _))
  exact ⟨i,by rw [←iv,hu,r,mul_one,pow_two]⟩

theorem classify {a b t : ℕ} (h : a*b=3*t^2) (c : a.Coprime b) :
    (∃ y, a=y^2) ∨ (∃ y, a=3*y^2) := by
  rcases Nat.prime_three.dvd_mul.mp (show 3 ∣ a*b by rw [h];simp) with e|e
  · obtain ⟨v,rfl⟩ := e
    obtain ⟨y,hy⟩ := extract (a:=v) (b:=b) (x:=t) (by nlinarith)
      (c.of_dvd_left (dvd_mul_left _ _))
    exact .inr ⟨y,by rw [hy]⟩
  obtain ⟨v,rfl⟩ := e
  exact .inl (extract (a:=a) (b:=v) (x:=t) (by nlinarith)
    (c.of_dvd_right (dvd_mul_left _ _)))

theorem primeBad {n : ℕ} (h : n%4=3) : ∃ p, p.Prime ∧ p∣n ∧ p%4=3 := by
  by_cases q : n.Prime
  · exact ⟨n,q,dvd_refl _,h⟩
  obtain ⟨m,⟨l,rfl⟩,a,b⟩ := Nat.exists_dvd_of_not_prime (by omega) q
  have lt : m < m*l := lt_of_le_of_ne (Nat.le_of_dvd (by omega) (dvd_mul_right _ _)) b
  have ml : 1 < m := by by_contra! no;rw [show m=0 by omega,zero_mul] at h;omega
  have ll : l < m*l := by nlinarith
  rw [Nat.mul_mod] at h
  have v : m%4=3 ∨ l%4=3 := by
    have := Nat.mod_lt m (by decide : 0<4)
    have := Nat.mod_lt l (by decide : 0<4)
    interval_cases m%4 <;> interval_cases l%4 <;> omega
  rcases v with v|v
  · obtain ⟨p,i,j,k⟩ := primeBad v
    exact ⟨p,i,dvd_mul_of_dvd_left j _,k⟩
  obtain ⟨p,i,j,k⟩ := primeBad v
  exact ⟨p,i,dvd_mul_of_dvd_right j _,k⟩
termination_by n

theorem noSq {n x : ℕ} (h : n%4=3) (v : n ∣ x^2+1) : False := by
  obtain ⟨p,i,j,k⟩ := primeBad h
  have : Fact p.Prime := ⟨i⟩
  have l := (ZMod.natCast_eq_zero_iff _ p).mpr (j.trans v)
  push_cast at l
  exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨x,by rw [←pow_two];exact (eq_neg_of_add_eq_zero_left l).symm⟩ k
end BitRace.Sq

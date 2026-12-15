import LucasTwoHidden

/-! 同一隐藏因子出现在两个相反方向，压去两次，先从整数等式消去 F。 -/
namespace LucasTwoCompress
variable {n F C e P r v : ℕ}

theorem exclude (hf : 1<F) (he : 1<e) (hr : 0<r) (hv : 0<v)
    (eq : C+6*e*r=6*F*e^2*r*v+e*v)
    (hc : C ≡ 1 [MOD P]) (ce : e ≡ 1 [MOD P])
    (size : (6*F+1)*C ≤ 6*F*P*e^2) : False := by
  have vv : 2 ≤ F*v := by nlinarith
  have hh : 12*r ≤ 6*F*r*v := by nlinarith [Nat.mul_le_mul_left r vv]
  let A := 6*F*r*v+v-6*r
  have recov : A+6*r=6*F*r*v+v := by unfold A;omega
  have big : 1<A := by omega
  have cls : A ≡ 1 [MOD P] := by
    have u := hc.add ((ce.mul_left 6).mul_right r)
    have w := ((((ce.pow 2).mul_left (6*F)).mul_right r).mul_right v).add (ce.mul_right v)
    rw [eq] at u
    have h := w.symm.trans u
    simp only [one_pow,mul_one,one_mul,←recov] at h
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl (6*r)) h
  have pa := Nat.le_of_dvd (by omega : 0<A-1) ((Nat.modEq_iff_dvd' big.le).mp cls.symm)
  have subs : 6*F*P*e^2 < 6*F*A*e^2 := by
    have : P<A := by omega
    gcongr
  have u : 6*F*e^2*v ≤ 6*F*e^2*v*r := Nat.le_mul_of_pos_right _ hr
  have w : 6*e*r ≤ 36*F*e*r*(e-1) := by
    have a : 1 ≤ F*(e-1) := Nat.mul_pos (by omega) (by omega)
    nlinarith [Nat.mul_le_mul_left (36*e*r) a]
  rw [Nat.mul_sub,Nat.mul_one] at w
  have positive : 0<6*e*r := by positivity
  have w' : 6*e*r+36*F*e*r ≤ 36*F*e*r*e := by omega
  have t : 6*F*A*e^2 ≤ (6*F+1)*C := by
    nlinarith only [u,w',Nat.zero_le ((6*F+1)*e*v),
      congrArg (fun z : ℕ => (6*F+1)*z) eq,congrArg (fun z : ℕ => 6*F*e^2*z) recov]
  exact (not_lt_of_ge (t.trans size)) subs

theorem oriented {x y : ℕ} (hf : 1<F) (he : 1<e) (de : e ∣ C)
    (shape : n+1=F*C) (xy : n=x*y) (hx : 1<x)
    (dir : x ≡ 1 [MOD 6*(F*e)]) (hc : C ≡ 1 [MOD P]) (ce : e ≡ 1 [MOD P])
    (size : (6*F+1)*C ≤ 6*F*P*e^2) : False := by
  obtain ⟨r,er⟩ := (Nat.modEq_iff_dvd' hx.le).mp dir.symm
  have dy : F*e ∣ y+1 := by
    have a : F*e ∣ n+1 := by rw [shape];exact mul_dvd_mul_left _ de
    have b : F*e ∣ (x-1)*y := by
      rw [er]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
    convert Nat.dvd_sub a b using 1
    rw [Nat.sub_mul,one_mul,xy];have : y≤x*y := by nlinarith
    omega
  obtain ⟨v,ev⟩ := dy
  have hr : 0<r := by by_contra! h;rw [show r=0 by omega,mul_zero] at er;omega
  have hv : 0<v := by by_contra! h;rw [show v=0 by omega,mul_zero] at ev;omega
  apply exclude hf he hr hv _ hc ce size
  have ex : x=6*(F*e)*r+1 := by omega
  apply Nat.eq_of_mul_eq_mul_left (show 0<F by omega)
  rw [mul_add,←shape,xy,ex]
  nlinarith only [congrArg (fun z : ℕ => (6*(F*e)*r+1)*z) ev]

theorem sound {s k : ℕ} (gt : 1<n) (con : n ≡ 1 [MOD 3])
    (shape : n+1=2^(s+3)*(2*k+1))
    (hc : 2*k+1 ≡ 1 [MOD P])
    (bound : ∀ e : ℕ, 1<e → e ∣ 2*k+1 → e ≡ 1 [MOD P] ∧
      (6*2^(s+3)+1)*(2*k+1) ≤ 6*2^(s+3)*P*e^2)
    (U V : ZMod n) (norm : U^2-3*V^2= -2)
    (ok : BitRace.Hidden.W (BitRace.Hidden.D (-2*U^2-2) (2^(s+2))) k=0) : n.Prime := by
  by_contra bad
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have d : p ∣ n := n.minFac_dvd
  have lt : p<n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) d) (fun e => bad (e ▸ hp))
  have f := hp.two_le
  have a : n%3=1 := con
  have b : 2 ∣ n+1 := by rw [shape];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have g : 3<p := by by_contra! r;interval_cases p <;> omega
  obtain ⟨e,he,de,dir⟩ := LucasTwoHidden.factor hp g d con shape U V norm ok
  obtain ⟨ce,hb⟩ := bound _ he de
  have hf : 1<2^(s+3) := one_lt_pow₀ (by decide) (by omega)
  have cp : n.Coprime (6*(2^(s+3)*e)) := by
    have u : n.Coprime 6 := by
      rw [show 6=2*3 by decide]
      apply Nat.Coprime.mul_right <;> rw [Nat.coprime_comm,Nat.Prime.coprime_iff_not_dvd
        (by decide : Nat.Prime _)] <;> omega
    apply u.mul_right
    apply (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).of_dvd_right
    rw [shape];exact mul_dvd_mul_left _ de
  have pc := (cp.of_dvd_left d).symm
  obtain ⟨y,xy⟩ := d
  have big : 1<y := by by_contra! r;interval_cases y <;> simp only [mul_zero,mul_one] at xy <;> omega
  rcases dir with h|h
  · exact oriented hf he de shape xy hp.one_lt h hc ce hb
  have z : y ≡ 1 [MOD 6*(2^(s+3)*e)] := by
    symm;apply (Nat.modEq_iff_dvd' big.le).mpr
    apply pc.dvd_of_dvd_mul_left
    rw [Nat.mul_sub,mul_one,←xy]
    exact (Nat.modEq_iff_dvd' lt.le).mp h
  exact oriented hf he de shape (xy.trans (mul_comm _ _)) big z hc ce hb
end LucasTwoCompress

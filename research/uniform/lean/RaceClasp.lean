import RaceThirteenOrder

/-! 两次取余。第一次只剩最小系数对，第二次用二进位排除它。 -/
namespace BitRace.Thirteen
set_option maxHeartbeats 1000000
private theorem strict (a b : ℕ) : a*b < (1+a)*(1+b) := by
  simp only [add_mul,one_mul,mul_add,mul_one]
  omega
variable {P H n c d e f B : ℕ}

theorem clasp {r s : ℕ} (ph : P=2*H) (pp : 4≤P)
    (main : n=1+3*P*c) (cn : c ≡ 1 [MOD 2*P])
    (ep : e ≡ 1 [MOD 2*P]) (fp : f ≡ 1 [MOD H])
    (ef : B≤e) (ff : H<f)
    (pos : 0<r) (ps : 0<s)
    (eq : n=(1+2*P*e*f*r)*(1+P*e*s))
    (dv : f ∣ n+1) (cap : 9*n ≤ 2*P^5*(P+1)^2)
    (bound : 3*n≤P^4*B^2) : False := by
  have pe : 0<P := by omega
  have pf : P≤2*f := by omega
  have tiny : 3*(r*s)<P := by
    by_contra! large
    have zz : P^4*B^2 ≤ 3*(2*P*e*f*r*(P*e*s)) := by
      calc
        _ = P^2*B^2*P*P := by ring
        _ ≤ P^2*e^2*(2*f)*(3*(r*s)) := by gcongr
        _ = _ := by ring
    have less : (2*P*e*f*r)*(P*e*s)<n := by rw [eq]; exact strict _ _
    omega
  have h : 3*c= e*(2*f*r+s+2*P*e*f*r*s) := by
    apply Nat.eq_of_mul_eq_mul_left pe
    linear_combination (norm := ring) eq-main
  have base : 2*f ≡ 2 [MOD P] := by
    rw [ph]
    simpa using fp.mul_left' 2
  have ce := cn.of_dvd (dvd_mul_left P 2)
  have ee := ep.of_dvd (dvd_mul_left P 2)
  have inn : 2*P*e*f*r*s ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr
    (by exact ⟨2*e*f*r*s,by ring⟩)
  have cg : 3 ≡ 2*r+s [MOD P] := by
    have m := (ce.mul_left 3).symm
    rw [h] at m
    simpa using m.trans (ee.mul (((base.mul_right r).add_right s).add inn))
  have lim : 2*r+s<P := by
    have l : r ≤ r*s := by nlinarith
    have k : s ≤ r*s := by nlinarith
    omega
  have val := Nat.ModEq.eq_of_lt_of_lt cg (by omega) lim
  rw [show r=1 by omega,show s=1 by omega] at h
  have ix : 2*P*e*f*1*1 ≡ 0 [MOD 2*P] := Nat.modEq_zero_iff_dvd.mpr
    ⟨e*f,by ring⟩
  have m := (cn.mul_left 3).symm
  rw [h] at m
  have cg2 : 3 ≡ 2*f+1 [MOD 2*P] := by
    simpa using m.trans (ep.mul ((Nat.ModEq.refl _).add ix))
  have df : 2*P ∣ 2*(f-1) := by
    rw [show 2*(f-1)=2*f+1-3 by omega]
    exact (Nat.modEq_iff_dvd' (by omega)).mp cg2
  obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) df
  have pk : 0<k := by by_contra! h0;rw [show k=0 by omega,mul_zero] at hk;omega
  have fk : f=1+P*k := by omega
  rw [show r=1 by omega,show s=1 by omega] at eq
  have un : f ∣ 2+P*e := by
    have hm : n+1=(2+P*e)+f*(2*P*e*(1+P*e)) := by rw [eq];ring
    rw [hm] at dv
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp dv
  obtain ⟨v,hv⟩ := un
  have pv : 2 ≡ v [MOD P] := by
    have fp' : f ≡ 1 [MOD P] := ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨k,hk⟩).symm
    have ge : 2+P*e ≡ 2 [MOD P] := by simp [Nat.ModEq]
    rw [hv] at ge
    simpa using ge.symm.trans (fp'.mul_right v)
  have vl : 2≤v := by
    by_contra! lt
    have := Nat.ModEq.eq_of_lt_of_lt pv (by omega) (by omega)
    omega
  obtain ⟨l,hl⟩ := (Nat.modEq_iff_dvd' vl).mp pv
  have jl : v=2+P*l := by omega
  have el : e=2*k+l+P*k*l := by
    rw [fk,jl] at hv
    apply Nat.eq_of_mul_eq_mul_left pe
    linear_combination hv
  have small : 1 ≡ 2*k+l [MOD P] := by
    have ge : e ≡ 2*k+l [MOD P] := by
      rw [el,mul_assoc P k l];simp [Nat.ModEq]
    exact ee.symm.trans ge
  have pl : 0<l := by
    by_contra! hh
    obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' (show 1≤e by omega)).mp ep.symm
    rw [show l=0 by omega,mul_zero] at el
    rw [mul_assoc] at hz
    omega
  have big : P+1≤2*k+l := by
    have tt := Nat.le_of_dvd (show 0<2*k+l-1 by omega)
      ((Nat.modEq_iff_dvd' (by omega)).mp small)
    omega
  have high : P*(P+1)≤3*e := by
    have hi : P+1 ≤ 3*(k*l) := by nlinarith
    have := Nat.mul_le_mul_left P hi
    rw [show P*(3*(k*l))=3*(P*k*l) by ring] at this
    omega
  have fg : P ≤ f := by have := Nat.mul_le_mul_left P pk; simp at this; omega
  have last : 2*P^5*(P+1)^2≤9*(2*P*e*f*(P*e)) := by
    calc
      _ = 2*P^2*(P*(P+1))^2*P := by ring
      _ ≤ 2*P^2*(3*e)^2*f := by gcongr
      _ = _ := by ring
  simp only [mul_one] at eq
  have ll := strict (2*P*e*f) (P*e)
  omega

theorem directCost (pp : 4≤P) (h : n≤P^6) :
    9*n≤2*P^5*(P+1)^2 ∧ 3*n≤P^4*(2*P)^2 := by
  have aux : 9*P≤2*(P+1)^2 := by nlinarith
  constructor
  · nlinarith [Nat.mul_le_mul_left (P^5) aux]
  · nlinarith

end BitRace.Thirteen

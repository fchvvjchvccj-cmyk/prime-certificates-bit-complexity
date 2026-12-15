import tools.e3.LiftKGate
namespace BitRace.LiftK
set_option maxHeartbeats 2000000
variable {n P k r s t l : ℕ}

theorem wider (pp : 2^192 ≤ P) (kp : 1≤k) (rp : 1≤r) (ord : r ≤ s)
    (size : (2*n)^5 ≤ P^31) (form : n=1+P*(1+P*t))
    (prod : n=(1+P*(1+P*k)*r)*(1+P*(1+P*k)*s)) :
    ∃ l : ℕ, 1≤l ∧ (k^2*r*l)^5 < P^6 ∧ r+s=1+P*l ∧
    (t:ℤ)=k+(l:ℤ)+P*k*l+(1+P*(k:ℤ))^2*(r*(1-(r:ℤ))+P*(r:ℤ)*l) := by
  let e := 1+P*k
  have pos : 0<P := by omega
  have c : 1+P*t=e*(r+s)+P*e^2*r*s := by
    apply Nat.eq_of_mul_eq_mul_left pos
    change n=(1+P*e*r)*(1+P*e*s) at prod
    nlinarith only [prod,form]
  have d : r+s ≡ 1 [MOD P] := by
    have h : e ≡ 1 [MOD P] := by simp [e,Nat.ModEq]
    have u : 1+P*t ≡ 1 [MOD P] := by simp [Nat.ModEq]
    rw [c] at u
    have v : e*(r+s) ≡ 1 [MOD P] := by
      simpa [Nat.ModEq,show P*e^2*r*s=P*(e^2*r*s) by ring] using u
    simpa using (h.symm.mul_right (r+s)).trans v
  obtain ⟨l,eq⟩ := (Nat.modEq_iff_dvd' (by omega : 1≤r+s)).mp d.symm
  have lp : 1≤l := Nat.pos_of_mul_pos_left (by omega : 0<P*l)
  have a : r+s=1+P*l := by omega
  refine ⟨l,lp,?_,a,?_⟩
  · have h : P^5*(k^2*r*l)<2*n := by
      have u := Nat.mul_lt_mul_of_pos_left (by omega : P*l<2*s)
        (show 0<P^2*e^2*r by unfold e;positivity)
      have b : P^5*(k^2*r*l)≤P^3*e^2*r*l := by
        rw [show P^5*(k^2*r*l)=P^3*(P*k)^2*r*l by ring]
        unfold e;gcongr;omega
      change n=(1+P*e*r)*(1+P*e*s) at prod
      nlinarith only [b,u,prod,show 0≤P*e*r by omega,show 0≤P*e*s by omega]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤P^25)
    calc
      _ = (P^5*(k^2*r*l))^5 := by rw [mul_pow (P^5),← pow_mul]
      _ < (2*n)^5 := Nat.pow_lt_pow_left h (by decide)
      _ ≤ P^31 := size
      _ = _ := by rw [← pow_add]
  · have y : 1+(P:ℤ)*t=(1+(P:ℤ)*k)*(r+(s:ℤ))+P*(1+(P:ℤ)*k)^2*r*s := by
      unfold e at c;exact_mod_cast c
    have z : (r:ℤ)+s=1+(P:ℤ)*l := by exact_mod_cast a
    apply mul_left_cancel₀ (show (P:ℤ)≠0 by omega)
    linear_combination y+(1+(P:ℤ)*k+P*(1+(P:ℤ)*k)^2*r)*z

theorem curveWindow (pp : 2^192≤P) (rp : 1≤r) (lp : 1≤l)
    (big : P^7≤k^20) (lim : (k^2*r*l)^5 < P^6)
    (eq : (t:ℤ)=k+(l:ℤ)+P*k*l+(1+P*(k:ℤ))^2*(r*(1-(r:ℤ))+P*(r:ℤ)*l)) :
    (r*l)^2<P ∧ k^5<P^3 ∧
    ∃ i : ℤ, -1 ≤ i ∧ i ≤ 1 ∧ low k r l=theta P t+i*P := by
  have pos : 0<P := by omega
  have u : (r*l)^2<P := by
    have m : (k^2*r*l)^20<P^24 := by
      rw [show 20=5*4 by decide,show 24=6*4 by decide,pow_mul,pow_mul]
      exact Nat.pow_lt_pow_left lim (by decide)
    by_contra! bad
    apply m.not_ge
    rw [show P^24=(P^7)^2*P^10 by ring,
      show (k^2*r*l)^20=(k^20)^2*((r*l)^2)^10 by ring]
    gcongr
  have v : k^5<P^3 := by
    by_contra! h
    apply lim.not_ge
    rw [show P^6=(P^3)^2 by ring,
      show (k^2*r*l)^5=(k^5)^2*(r*l)^5 by ring]
    exact (Nat.pow_le_pow_left h 2).trans (le_mul_of_one_le_right (by omega) (Nat.one_le_pow _ _ (by positivity)))
  have kl : 2*k<P := by
    by_contra! h
    have m := Nat.pow_le_pow_left h 5
    rw [mul_pow] at m
    have g : 32*P^3≤P^5 := by
      rw [show P^5=P^2*P^3 by ring];gcongr; nlinarith
    linarith
  have rr := le_mul_of_one_le_right (Nat.zero_le r) lp
  have ll := le_mul_of_one_le_left (Nat.zero_le l) rp
  have rr2 := (Nat.pow_le_pow_left rr 2).trans_lt u
  have ll2 := (Nat.pow_le_pow_left ll 2).trans_lt u
  have lt : 2*l<P := by nlinarith
  have a : -(P:ℤ)<low k r l ∧ low k r l<P := by
    unfold low
    have m : (r:ℤ)^2<P := by exact_mod_cast rr2
    constructor <;> nlinarith
  have h : (t:ℤ)=low k r l+P*(high k r l+P*rest P k r l) := by
    rw [eq];unfold low high rest;ring
  have z : theta P t=bal P (low k r l) := by
    unfold theta bal
    rw [h,show ∀ a b : ℤ, a+P*b+(P:ℤ)/2=a+(P:ℤ)/2+P*b by intros;ring,Int.add_mul_emod_self_left]
  refine ⟨u,v,(low k r l+(P:ℤ)/2)/P,?_,?_,?_⟩
  · rw [Int.le_ediv_iff_mul_le (by omega : (0:ℤ)<P)];omega
  · apply Int.lt_add_one_iff.mp
    rw [Int.ediv_lt_iff_lt_mul (by omega : (0:ℤ)<P)];omega
  · rw [z,bal,mul_comm _ (P:ℤ)]
    have h := Int.emod_add_mul_ediv (low k r l+(P:ℤ)/2) P
    omega
end BitRace.LiftK

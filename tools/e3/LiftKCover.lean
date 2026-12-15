import tools.e3.LiftKElim
import tools.e3.FoldEnd
namespace BitRace.LiftK
set_option maxHeartbeats 2000000
variable {n P k r s t l : ℕ}

theorem unpack (pp : 2^192 ≤ P) (kp : 1≤k) (rp : 1≤r) (ord : r ≤ s)
    (size : (2*n)^32 ≤ P^193) (form : n=1+P*(1+P*t))
    (prod : n=(1+P*(1+P*k)*r)*(1+P*(1+P*k)*s)) :
    ∃ l : ℕ, 1≤l ∧ (k^2*r*l)^64 < P^66 ∧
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
  refine ⟨l,lp,?_,?_⟩
  · have h : P^5*(k^2*r*l)<2*n := by
      have u := Nat.mul_lt_mul_of_pos_left (by omega : P*l<2*s)
        (show 0<P^2*e^2*r by unfold e;positivity)
      have b : P^5*(k^2*r*l)≤P^3*e^2*r*l := by
        rw [show P^5*(k^2*r*l)=P^3*(P*k)^2*r*l by ring]
        unfold e;gcongr;omega
      change n=(1+P*e*r)*(1+P*e*s) at prod
      nlinarith only [b,u,prod,show 0≤P*e*r by omega,show 0≤P*e*s by omega]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤P^320)
    calc
      _ = (P^5*(k^2*r*l))^64 := by rw [mul_pow (P^5),← pow_mul]
      _ < (2*n)^64 := Nat.pow_lt_pow_left h (by decide)
      _ ≤ P^386 := by
        rw [show 64=32*2 by decide,show 386=193*2 by decide,pow_mul,pow_mul];gcongr
      _ = _ := by rw [← pow_add]
  · have y : 1+(P:ℤ)*t=(1+(P:ℤ)*k)*(r+(s:ℤ))+P*(1+(P:ℤ)*k)^2*r*s := by
      unfold e at c;exact_mod_cast c
    have z : (r:ℤ)+s=1+(P:ℤ)*l := by exact_mod_cast a
    apply mul_left_cancel₀ (show (P:ℤ)≠0 by omega)
    linear_combination y+(1+(P:ℤ)*k+P*(1+(P:ℤ)*k)^2*r)*z
end BitRace.LiftK

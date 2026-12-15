import tools.e3.FoldCarry
namespace BitRace.Fold
set_option maxHeartbeats 1400000
variable {n P k l e r s t m θ z : ℤ}

theorem cut (pp : 32≤P) (kp : 1≤k) (lp : 1≤l) (rp : 1≤r)
    (eq : e=1+P*k) (prod : n=(1+P*e*r)*(1+P*e*s))
    (large : P*l<2*s) (le : 64*n ≤ P^4*e^2) (le' : 4096*n^2 ≤ P^13) :
    32*(r*l)<P ∧ 1024*(k^2*r*l)^2<P^3 := by
  have ep : 0<e := by rw [eq];positivity
  have sp : 0<s := by
    have : 0<P*l := by positivity
    omega
  have low : P^3*e^2*r*l<2*n := by
    have h := mul_lt_mul_of_pos_left large (show 0<P^2*e^2*r by positivity)
    nlinarith only [h,prod,show 0<P*e*r by positivity,show 0<P*e*s by positivity]
  constructor
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ P^3*e^2)
    linarith only [low,le]
  · have low' : P^5*(k^2*r*l)<2*n := by
      calc
        _ = P^3*(P*k)^2*r*l := by ring
        _ ≤ P^3*e^2*r*l := by gcongr;omega
        _ < _ := low
    have u : (P^5*(k^2*r*l))^2 < (2*n)^2 := by gcongr
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ P^10)
    linarith only [u,le']

theorem impossible (pp : 32 ≤ P) (kp : 1≤k) (rp : 1≤r) (ord : r ≤ s)
    (eq : e=1+P*k) (prod : n=(1+P*e*r)*(1+P*e*s))
    (form : n=1+P*(1+P*t))
    (le : 64*n ≤ P^4*e^2) (le' : 4096*n^2 ≤ P^13)
    (th : 2*θ=P+2) (lo : P ≤ 4*m) (hi : 4*m ≤ 3*P)
    (digits : t=θ+P*m+P^2*z) : False := by
  have c : 1+P*t=e*(r+s)+P*e^2*r*s := by
    apply mul_left_cancel₀ (show P≠0 by omega)
    linear_combination prod-form
  let l := t-k*(r+s)-e^2*r*s
  have a : r+s=1+P*l := by
    unfold l
    linear_combination -c - (r+s)*eq
  have lp : 1≤l := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤P) (by omega : l≤0)
    omega
  obtain ⟨small,size⟩ := cut pp kp lp rp eq prod (by omega) le le'
  apply carry pp kp lp rp size small th lo hi z
  rw [← digits,← eq]
  have p : t=l+k*(r+s)+e^2*r*s := by unfold l;ring
  linear_combination p + (k+e^2*r)*a
end BitRace.Fold

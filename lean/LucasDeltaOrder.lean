import LucasDelta
/-! 重复块的实际阶。多出来的奇因子只在证明内消去。 -/
namespace LucasDeltaOrder
open LucasDelta BitRace.Hidden
variable {E : Type} [Field E] {x u : E} {F e K t a b k s : ℕ}

theorem repeatOrder (hk : Odd K) (de : e ∣ K) (he : 1<e) (hf : 0<F)
    (h : orderOf (x^(K^t))=F*e) :
    ∃ j : ℕ, Odd j ∧ orderOf (x^j)=F*e^(t+1) := by
  have kp : 0<K := by obtain ⟨c,hc⟩ := hk;omega
  rw [orderOf_pow' _ (by positivity : K^t≠0)] at h
  let g := (orderOf x).gcd (K^t)
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (by positivity)
  have dx : g ∣ orderOf x := Nat.gcd_dvd_left ..
  have dk : g ∣ K^t := Nat.gcd_dvd_right ..
  have cp := Nat.coprime_div_gcd_div_gcd gp
  rw [h] at cp
  have cc := (cp.of_dvd_left (dvd_mul_left e F)).pow_left t
  have dv : e^t ∣ g := cc.dvd_of_dvd_mul_right (by
    rw [Nat.mul_div_cancel' dk];exact pow_dvd_pow_of_dvd de _)
  obtain ⟨j,gj⟩ := dv
  have oj := (hk.pow (n:=t)).of_dvd_nat ((show j ∣ g by rw [gj];exact dvd_mul_left ..).trans dk)
  have eq : orderOf x=F*e^(t+1)*j := by
    rw [←Nat.div_mul_cancel dx,h,gj,pow_succ];ring
  refine ⟨j,oj,?_⟩
  have pos : 0<F*e^(t+1) := by positivity
  have nz : orderOf x≠0 := by
    obtain ⟨l,hh⟩ := oj
    rw [eq,hh];positivity
  have v := orderOf_pow_orderOf_div nz (show F*e^(t+1) ∣ orderOf x by
    rw [eq];exact dvd_mul_right ..)
  rwa [eq,Nat.mul_div_cancel_left _ pos] at v

theorem branch (unit : x*u=1) (odd : (-1:E)≠1) (nz : ((2*k+1:ℕ):E)≠0)
    (od : Odd a) (ok : W (D (D (x+u) (2^(s+2)*(2*k+1)^t)) a) k=0) :
    ∃ e : ℕ, 1<e ∧ e ∣ 2*k+1 ∧ ∃ d : ℕ, Odd d ∧
      orderOf (x^d)=2^(s+3)*e^(t+1) := by
  let K := 2*k+1
  have pow (j : ℕ) : x^j*u^j=1 := by rw [←mul_pow,unit,one_pow]
  have h : W (D ( (x^a)^(K^t)+(u^a)^(K^t)) (2^(s+2))) k=0 := by
    have e : 2^(s+2)*(2*k+1)^t*a=a*K^t*2^(s+2) := by unfold K;ring
    rw [traceD unit,traceD (pow _),←pow_mul,←pow_mul,e] at ok
    rw [←pow_mul,←pow_mul,traceD (pow _),←pow_mul,←pow_mul];exact ok
  obtain ⟨e,he,de,v⟩ := traceOrder (by rw [←mul_pow,←mul_pow,unit,one_pow,one_pow]) odd nz h
  obtain ⟨j,oj,eq⟩ := repeatOrder (show Odd K from ⟨k,rfl⟩) de he (by positivity) v
  exact ⟨e,he,de,a*j,od.mul oj,by rw [pow_mul];exact eq⟩

theorem select (unit : x*u=1) (odd : (-1:E)≠1) (nz : ((2*k+1:ℕ):E)≠0)
    (ab : b≤a) (od : Odd (a+b))
    (ok : let R := D (x+u) (2^(s+2)*(2*k+1)^t)
          Q (D R a) (-D R b) (2*k+1)=0) :
    ∃ e : ℕ, 1<e ∧ e ∣ 2*k+1 ∧ ∃ d : ℕ, Odd d ∧
      orderOf (x^d)=2^(s+3)*e^(t+1) := by
  dsimp only at ok
  rw [split _ _ _ _ ab,mul_eq_zero] at ok
  rcases ok with h|h
  · exact branch unit odd nz od h
  · apply branch unit odd nz _ h
    rw [Nat.odd_iff] at od ⊢
    omega
end LucasDeltaOrder

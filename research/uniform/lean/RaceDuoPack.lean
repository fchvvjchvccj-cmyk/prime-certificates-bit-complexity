import RaceDuoDigit
import HiddenOrder

/-! 短化外验。两共轭的范数只查二部，局部阶的奇部不需要求出。 -/
namespace BitRace.Duo
variable {K : Type*} [Field K] {x y : K} {n m D s r : ℕ}

theorem compact (odd : (-1:K) ≠ 1) (ny : y≠0) (nx : x≠0)
    (k : ℕ) (km : n+1=2*k) (dk : D ∣ k) (ko : Odd k)
    (top : x^D= -y^D) (ne : x≠ -y)
    (norm : (x*y)^((n-1)/2)= -1) :
    x^n=y ∧ x^((n^2-1)/2)= -1 ∧ ∃ f, 1<f ∧ f ∣ D ∧ f ∣ orderOf x := by
  obtain ⟨l,hl⟩ := dk
  have ol : Odd l := (Nat.odd_mul.mp (hl ▸ ko : Odd (D*l))).2
  have a : x^k= -y^k := by rw [hl,pow_mul,pow_mul,top,ol.neg_pow]
  have b : x^(n+1)=x*y := by
    have b1 : (x*y)^k= -(x*y) := by
      rw [show k=(n-1)/2+1 by omega,pow_succ,norm,neg_one_mul]
    rw [mul_pow,a] at b1
    rw [km,mul_comm 2 k,pow_mul,a]
    linear_combination -b1
  have main : x^n=y := mul_left_cancel₀ nx (by rw [←pow_succ',b])
  have full := half (n:=n) km.symm (isUnit_iff_ne_zero.mpr (mul_ne_zero nx ny))
    (rfl : x^k=x^k) (by rw [a,neg_neg]) (by rw [←pow_mul,mul_comm,←km,b])
  have z : (x/y)^D= -1 := by rw [div_pow,top,neg_div,div_self (pow_ne_zero _ ny)]
  have diff : (x/y)^2≠1 := by
    intro h
    rcases sq_eq_one_iff.mp h with h|h
    · rw [h,one_pow] at z;exact odd z.symm
    · exact ne (by simpa using (div_eq_iff ny).mp h)
  obtain ⟨f,pf,df,ef⟩ := Hidden.evenForce (s:=0) odd (by simpa using z : ((x/y)^(2^0))^D= -1)
    (by simpa using diff)
  refine ⟨main,full.2.2,f,pf,df,?_⟩
  apply dvd_trans (show f ∣ orderOf (x/y) by rw [ef];exact dvd_mul_left _ _)
  apply orderOf_dvd_of_pow_eq_one
  rw [div_pow,←main,pow_right_comm,pow_orderOf_eq_one,one_pow,div_one]

theorem packPrime (big : 1<n) (on' : Odd n) (pr : r.Prime) (dv : r ∣ n)
    (ms : m=2^(s+1)) (mp : 4 ≤ m) (me : m%2=0)
    (mres : n ≡ 1+m [MOD 2*m]) (side : Odd D) (z : ZMod D) (aux : z^(2^s)= -1)
    (k t : ℕ) (km : n+1=2*k) (dk : D ∣ k) (ko : Odd k)
    (split : n^2-1=2^(s+2)*(2*t+1))
    (odd : (-1:K) ≠ 1) (ny : y≠0) (nx : x≠0) (top : x^D= -y^D) (ne : x≠ -y)
    (norm : (x*y)^((n-1)/2)= -1)
    (fr : x^r=x ∨ x^r=y)
    (cap : 5*n<2*((n-1)/m%m)*m^4) : n.Prime := by
  obtain ⟨main,neg,f,pf,df,fd⟩ := compact odd ny nx k km dk ko top ne norm
  have unit : IsUnit x := isUnit_iff_ne_zero.mpr nx
  have ev : 2 ∣ n^2-1 := by rw [split]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have full : x^(n^2-1)=1 := by
    conv => lhs;rw [← Nat.div_mul_cancel ev,pow_mul,neg]
    ring
  have d := orderOf_dvd_of_pow_eq_one full
  have tw := Thirteen.forceTwo split d (fun h => odd (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h)))
  have per : n^2 ≡ 1 [MOD orderOf x] :=
    ((Nat.modEq_iff_dvd' (by nlinarith : 1≤n^2)).mpr d).symm
  have dir : r ≡ 1 [MOD orderOf x] ∨ r ≡ n [MOD orderOf x] :=
    fr.imp (fun h => aligned unit (h.trans (pow_one _).symm))
      (fun h => aligned unit (h.trans main.symm))
  have co := (Nat.coprime_two_left.mpr (side.of_dvd_nat df)).pow_left (s+2)
  apply digit big on' pr dv dir per mp me mres pf _ _ _ cap
  · rw [ms];exact Thirteen.auxiliary side z aux f df
  · rw [km,Nat.mul_div_cancel_left _ (by decide : 0<2)];exact df.trans dk
  · rw [ms,←pow_succ'];exact co.mul_dvd_of_dvd_of_dvd tw fd

end BitRace.Duo

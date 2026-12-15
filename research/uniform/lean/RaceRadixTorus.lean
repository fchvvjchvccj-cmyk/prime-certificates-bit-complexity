import RaceRadixParts

/-! 高二进赋值分支。在非分裂二次环的范数一群上只投影一次。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Radix
open Twist PlusTrace
variable {R : Type} [CommRing R]

theorem coordinate {a b z : R} (inv : a*b=1) (coord : (a-b)^2=3*z^2) :
    seed z= -(a^2) + -(b^2) ∧ (-(a^2))*(-(b^2))=1 := by
  constructor
  · unfold seed
    linear_combination coord + 2*inv
  · rw [neg_mul_neg,←mul_pow,inv,one_pow]

variable {K : Type} [Field K] {H : ℕ} {x y : K}

theorem exactOrder (two : (2:K)≠0) (odd : Odd H) (hp : 0<H) :
    orderOf (-(x^2))=H ↔ orderOf x=4*H := by
  have neg : (-1:K)≠1 := by intro h;apply two;linear_combination -h
  have flip : (-(x^2))^H=1 ↔ x^(2*H)= -1 := by rw [odd.neg_pow,←pow_mul,neg_eq_iff_eq_neg]
  have square (j : ℕ) : ((-(x^2))^j)^2=x^(4*j) := by
    rw [←pow_mul,mul_comm j,pow_mul,neg_sq,←pow_mul,←pow_mul];ring
  constructor
  · intro exactH
    have e := flip.mp (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq exactH))
    apply Nat.dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      rw [←square,←show orderOf (-(x^2))=H from exactH,pow_orderOf_eq_one,one_pow]
    have z : H ∣ orderOf x := by
      have f : orderOf (-(x^2)) ∣ orderOf x*2 := by
        apply orderOf_dvd_of_pow_eq_one
        rw [pow_mul,square,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
      rw [exactH] at f
      exact (Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_right f
    have p : 4 ∣ orderOf x := by
      have k : 2 ∣ orderOf x := by
        rcases Nat.even_or_odd (orderOf x) with even|o
        · exact even.two_dvd
        have bad : (x^(2*H))^(orderOf x)=1 := by
          rw [←pow_mul,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
        rw [e,o.neg_pow,one_pow] at bad
        contradiction
      obtain ⟨i,hi⟩ := k
      rcases Nat.even_or_odd i with even|o
      · obtain ⟨j,hj⟩ := even
        exact ⟨j,by omega⟩
      have bad : (x^(2*H))^i=1 := by
        rw [←pow_mul,show 2*H*i=orderOf x*H by rw [hi];ring,pow_mul,pow_orderOf_eq_one,one_pow]
      rw [e,o.neg_pow,one_pow] at bad
      contradiction
    exact (show Nat.Coprime 4 H from (Nat.coprime_two_left.mpr odd).pow_left 2).mul_dvd_of_dvd_of_dvd p z
  · intro exactX
    have f : x^(4*H)=1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq exactX)
    have g : x^(2*H)≠1 := by
      intro h
      have le := Nat.le_of_dvd (by positivity : 0<2*H) (orderOf_dvd_of_pow_eq_one h)
      omega
    have h : x^(2*H)= -1 := by
      have prod : (x^(2*H)-1)*(x^(2*H)+1)=0 := by
        rw [show 4*H=2*H*2 by ring,pow_mul] at f
        linear_combination f
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr g))
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (flip.mpr h))
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4)
    rw [←exactX,orderOf_dvd_iff_pow_eq_one,←square,pow_orderOf_eq_one,one_pow]

theorem ratio {u a b z : K} (hu : u≠0) (h3 : (3:K)≠0) (h2 : (2:K)≠0)
    (xy : x*y=1) (sum : (u^2-3)*(x+y)=2*(u^2+3))
    (hz : 6*u*z=(u^2-3)*(x*a+y*b)-(u^2+3)*(a+b)) :
    (a-b)^2=3*z^2 := by
  have h : 12*u*z=(u^2-3)*(x-y)*(a-b) := by linear_combination 2*hz + (a+b)*sum
  have d : ((u^2-3)*(x-y))^2=48*u^2 := by
    linear_combination ((u^2-3)*(x+y)+2*(u^2+3))*sum-4*(u^2-3)^2*xy
  apply mul_left_cancel₀ (show (48:K)*u^2≠0 by
    rw [show (48:K)=3*2^4 by ring];exact mul_ne_zero (mul_ne_zero h3 (pow_ne_zero _ h2)) (pow_ne_zero _ hu))
  rw [←d,←mul_pow,←h,d]
  ring

end BitRace.OrbitEnd.Joint.SumGate.Radix

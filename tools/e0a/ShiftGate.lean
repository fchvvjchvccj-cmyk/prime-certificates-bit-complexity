import ShiftCore
namespace BitRace.Shift

theorem lift {R : Type*} [Monoid R] {x : R} {p d : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ d) (h : orderOf (x^p)=d) : orderOf x=d*p := by
  have a : d ∣ orderOf x := by
    rw [←h]
    exact orderOf_dvd_of_pow_eq_one (by rw [←pow_mul,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow])
  obtain ⟨m,hm⟩ := a
  have b : orderOf x ∣ d*p := orderOf_dvd_of_pow_eq_one (by
    rw [mul_comm,pow_mul,←h,pow_orderOf_eq_one])
  by_cases z : d=0
  · rw [hm,z];simp
  rw [hm] at b
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left (by omega) b) with i|i
  · rw [i,mul_one] at hm
    obtain ⟨j,hj⟩ := hd
    have t : (x^p)^j=1 := by rw [←pow_mul,←hj,←hm,pow_orderOf_eq_one]
    have r := Nat.le_of_dvd (show 0 < j by by_contra! no;rw [show j=0 by omega,mul_zero] at hj;omega)
      (orderOf_dvd_of_pow_eq_one t)
    rw [h] at r
    nlinarith [hp.two_le]
  · rw [hm,i]

theorem exactOrder {R : Type*} [Monoid R] (x : R) (u v : ℕ)
    (h : orderOf (x^(2^u*3^v))=24) : orderOf x=24*(2^u*3^v) := by
  induction u generalizing x with
  | zero =>
    simp only [pow_zero,one_mul] at *
    induction v generalizing x with
    | zero => simpa using h
    | succ v ih =>
      rw [pow_succ',pow_mul] at h
      rw [lift Nat.prime_three (dvd_mul_of_dvd_left (show 3 ∣ 24 by decide) _) (ih _ h),
        pow_succ 3 v,mul_assoc]
  | succ u ih =>
    rw [pow_succ',mul_assoc,pow_mul] at h
    rw [lift Nat.prime_two (dvd_mul_of_dvd_left (show 2 ∣ 24 by decide) _) (ih _ h),
        pow_succ 2 u]
    ring

theorem terminal {n t H u v j : ℕ} (s : n+H^2=H^4+1) (b : H=3*t^2)
    (et : 2 ∣ t) (factor : H=24*(2^u*3^v)) (clean : Plus.Clean H)
    (unit : Nat.Coprime 24 j) (x : ZMod n)
    (hit : x^(2^u*3^v)=(Ray.root (t:ZMod n) H)^j) : n.Prime := by
  have big : 2≤H := by rw [factor];nlinarith [show 0 < 2^u*3^v by positivity]
  apply Plus.gate big s clean
  let q := n.minFac
  have qp : q.Prime := Nat.minFac_prime (by
    intro h
    nlinarith [show H^2≥4 by nlinarith])
  have d : q ∣ n := Nat.minFac_dvd n
  have : Fact q.Prime := ⟨qp⟩
  refine ⟨q,qp,d,?_⟩
  let y := ZMod.castHom d (ZMod q) x
  have e : y^(2^u*3^v)=(Ray.root (t:ZMod q) H)^j := by
    simpa only [y,Ray.root,map_pow,map_mul,map_sub,map_ofNat,map_natCast] using
      congrArg (ZMod.castHom d (ZMod q)) hit
  have o : orderOf y=H := by
    rw [factor]
    apply exactOrder
    have jn : j≠0 := by intro h;rw [h] at unit;revert unit;decide
    rw [e,orderOf_pow' _ jn,Ray.localOrder qp d s b et,unit.gcd_eq_one,Nat.div_one]
  have nz : y≠0 := by
    intro yy
    have a := pow_orderOf_eq_one y
    rw [o,yy,zero_pow (by omega)] at a
    exact zero_ne_one a
  rw [←o]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

end BitRace.Shift

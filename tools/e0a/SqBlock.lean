import SqSymbol
namespace BitRace.Sq

theorem short {A v x y : ℕ} (a : 0<A) (h : 0<x) (j : 0<y)
    (eq : (1+A*x)*(1+A*y)+A*v^4=(A*v^4)^2+1) :
    ∃ k, 0<k ∧ x+y+v^4=k*A ∧ x*y+k=v^8 ∧ k*A≤v^8+v^4 := by
  have e : x+y+v^4+A*(x*y)=A*v^8 := by
    apply Nat.eq_of_mul_eq_mul_left a
    nlinarith
  have t : x*y<v^8 := by
    apply lt_of_mul_lt_mul_left _ a.le
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le t.le
  have f : x+y+v^4=k*A := by rw [hk,mul_add] at e;nlinarith
  exact ⟨k,by omega,f,hk.symm,by nlinarith [Int.mul_nonneg (show 0≤(x:ℤ)-1 by omega) (show 0≤(y:ℤ)-1 by omega)]⟩

theorem noTrial {N A v q : ℕ} (s : N+A*v^4=(A*v^4)^2+1) (h : v^8+v^4<A)
    (p : q.Prime) (d : q ∣ N) (gate : A ∣ q-1) : N.Prime := by
  obtain ⟨l,rfl⟩ := d
  obtain ⟨x,hx⟩ := gate
  have q1 := p.one_lt
  have b : q=1+A*x := by omega
  by_cases o : l=1
  · simpa [o]
  have a : 0<A := by omega
  have y : 1<l := by
    by_contra! bad
    rw [show l=0 by omega,mul_zero] at s
    nlinarith
  have f : l+A*(x*l+v^4)=1+A*(A*v^8) := by rw [b] at s;nlinarith
  have l1 : x*l+v^4≤A*v^8 := by
    apply le_of_mul_le_mul_left _ a
    omega
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le l1
  have bl : l=1+A*w := by rw [hw] at f;nlinarith
  rw [b,bl] at s
  obtain ⟨k,t,_,_,z⟩ := short a (by by_contra! no;rw [show x=0 by omega,mul_zero] at b;omega)
    (by by_contra! no;rw [show w=0 by omega,mul_zero] at bl;omega) s
  nlinarith

theorem block {N H t A v u w j : ℕ} (s : N+H^2=H^4+1) (ht : H=3*t^2)
    (et : 2 ∣ t) (_shape : H^2=A*v^4) (ap : A=24*(2^u*3^w))
    (unit : Nat.Coprime 24 j) (x : ZMod N)
    (hit : x^(2^u*3^w)=(Ray.root (t:ZMod N) H)^j)
    (q : ℕ) (p : q.Prime) (d : q ∣ N) : A ∣ q-1 := by
  let y := ZMod.castHom d (ZMod q) x
  have he : y^(2^u*3^w)=(Ray.root (t:ZMod q) H)^j := by
    simpa only [y,Ray.root,map_pow,map_mul,map_sub,map_ofNat,map_natCast] using
      congrArg (ZMod.castHom d (ZMod q)) hit
  have o : orderOf y=A := by
    rw [ap]
    apply Shift.exactOrder
    have jn : j≠0 := by intro h;rw [h] at unit;revert unit;decide
    rw [he,orderOf_pow' _ jn,Ray.localOrder p d s ht et,unit.gcd_eq_one,Nat.div_one]
  have : Fact q.Prime := ⟨p⟩
  have nz : y≠0 := by
    intro yy
    have a := pow_orderOf_eq_one y
    rw [o,yy,zero_pow (by rw [ap];positivity)] at a
    exact zero_ne_one a
  rw [←o]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

theorem leaf {R : Type*} [CommMonoid R] {w y : R} {l t : ℕ}
    (v : l*l=1+24*t) (h : y^l=w) (hw : w^24=1) :
    y^24=1 ↔ y=w^l := by
  constructor
  · intro u
    rw [←h,←pow_mul,v,pow_add,pow_mul,u,one_pow,pow_one,mul_one]
  · rintro rfl
    rw [←pow_mul,mul_comm,pow_mul,hw,one_pow]

theorem preserve {R : Type*} [CommMonoid R] (x y : R) {a r : ℕ} (d : r ∣ a) (h : y^r=1) :
    (x*y)^a=x^a := by
  obtain ⟨l,rfl⟩ := d
  rw [mul_pow,pow_mul y,h,one_pow,mul_one]

theorem repair {R : Type*} [CommMonoid R] (x g : R) {b l c h : ℕ}
    (p : Nat.Coprime l c) (t : (g^(h*b))^l=1) (miss : x^(b*c)=1) :
    (x*g^h)^(b*c)=1 ↔ g^(h*b)=1 := by
  rw [mul_pow,miss,one_mul,←pow_mul,←mul_assoc,pow_mul]
  constructor
  · intro f
    have a := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one t) (orderOf_dvd_of_pow_eq_one f)
    rw [p.gcd_eq_one] at a
    simpa using (orderOf_dvd_iff_pow_eq_one.mp a)
  · intro f;rw [f,one_pow]
end BitRace.Sq

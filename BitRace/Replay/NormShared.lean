import BitRace.Replay.NormTwinRoot

/-! 任意两个相差 4c 的判别式。单位差允许从两个根恢复一个归一化参数。 -/
namespace BitRace.NormOrbit

section
variable {R : Type} [CommRing R] {D E c t : R}

def joint (D c t : R) := (1+c*t^2)^2-D*t^2

theorem joint_iff (gap : D-E=4*c) (unit : IsUnit (D-E)) :
    (IsSquare D ∧ IsSquare E) ↔ ∃ t : R, joint D c t=0 := by
  constructor
  · rintro ⟨⟨r,rfl⟩,⟨s,rfl⟩⟩
    have hu : IsUnit (r+s) := isUnit_of_mul_isUnit_left (y:=r-s)
      (by rw [show (r+s)*(r-s)=r*r-s*s by ring];exact unit)
    have four : IsUnit (4:R) := isUnit_of_mul_isUnit_left (y:=c) (gap ▸ unit)
    let t : R := 2*↑hu.unit⁻¹
    have sum : (r+s)*t=2 := by
      unfold t
      rw [mul_left_comm,hu.mul_val_inv,mul_one]
    have left : 1+c*t^2=r*t := by
      apply four.mul_left_cancel
      linear_combination -t^2*gap + ((r-s)*t-2)*sum
    refine ⟨t,?_⟩
    rw [joint,left];ring
  · rintro ⟨t,eq⟩
    unfold joint at eq
    have ht : IsUnit t := isUnit_of_mul_isUnit_left (y:=D*t-2*c*t-c^2*t^3)
      (by rw [show t*(D*t-2*c*t-c^2*t^3)=1 by linear_combination -eq];exact isUnit_one)
    have solve (x y : R) (h : x^2-y*t^2=0) : IsSquare y := by
      refine ⟨x*↑ht.unit⁻¹,?_⟩
      rw [←sq,mul_pow,sub_eq_zero.mp h,mul_assoc,←mul_pow,ht.mul_val_inv]
      ring
    exact ⟨solve _ _ eq,solve (1-c*t^2) E (by linear_combination eq+t^2*gap)⟩

end

namespace Twin

theorem bySquare {n h : ℕ} [NeZero n] (hh : h.Prime) (ho : Odd h) (odd : Odd n)
    (cp : n.Coprime h) (period : IsPrimitiveRoot (n:ZMod h) (h/2))
    (sq : IsSquare (disc h:ZMod n)) : Orbit n h := by
  obtain ⟨r,hr⟩ := sq
  refine ⟨cp,period,restricts (x:=(r.val:ℤ)) (y:=1) hh ho odd cp (by simp) ?_ period⟩
  rw [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_one,hr]
  ring

theorem different {n h k : ℕ} [NeZero n] (odd : Odd n)
    (hh : h.Prime) (ho : Odd h) (hk : k.Prime) (ko : Odd k)
    (cp : n.Coprime h) (cq : n.Coprime k)
    (p : IsPrimitiveRoot (n:ZMod h) (h/2)) (q : IsPrimitiveRoot (n:ZMod k) (k/2))
    (c t : ZMod n) (gap : (disc h:ZMod n)-disc k=4*c)
    (unit : IsUnit ((disc h:ZMod n)-disc k)) (test : joint (disc h:ZMod n) c t=0) :
    Orbit n h ∧ Orbit n k := by
  obtain ⟨r,s⟩ := (joint_iff gap unit).mpr ⟨t,test⟩
  exact ⟨bySquare hh ho odd cp p r,bySquare hk ko odd cq q s⟩

theorem freeUnit {n a : ℕ} (dv : n ∣ form a 1) : (a*1).Coprime n := by
  rw [mul_one]
  apply Nat.Coprime.of_dvd_right dv
  rw [form,one_pow,one_pow,Nat.coprime_add_iff_left
    (dvd_mul_of_dvd_right (dvd_pow_self a (by decide : 4≠0)) 9),
    Nat.coprime_add_iff_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self a (by decide : 2≠0)) 13) 1)]
  exact Nat.coprime_one_right _

theorem single {n : ℕ} [NeZero n] (hn : Nat.Coprime 6 n) :
    (IsSquare (-7:ZMod n) ∧ IsSquare (-19:ZMod n)) ↔
      ∃ a : ℕ, a<n ∧ n ∣ form a 1 := by
  have unit : IsUnit ((-7:ZMod n)- -19) := by
    have z := (ZMod.isUnit_iff_coprime _ _).mpr
      ((hn.of_dvd_left (by decide : 2 ∣ 6)).mul_left hn)
    rw [show (↑(2*6:ℕ):ZMod n)= -7- -19 by push_cast;ring] at z
    exact z
  constructor
  · intro p
    obtain ⟨t,h⟩ := (joint_iff (c:=3) (by ring) unit).mp p
    refine ⟨t.val,ZMod.val_lt _,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    unfold form
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold joint at h
    linear_combination h
  · rintro ⟨_,_,h⟩
    exact recover (freeUnit h) h

theorem lowerBits {n a : ℕ} (h : n ∣ form a 1) : n.size≤4*a.size+5 := by
  have up := Nat.lt_size_self a
  have pa : a^2≤(2^a.size)^4 := (Nat.pow_le_pow_left up.le 2).trans
    (Nat.pow_le_pow_right (by positivity) (by decide))
  have pb := Nat.pow_le_pow_left up.le 4
  have e := Nat.le_of_dvd (by unfold form;positivity) h
  apply Nat.size_le.mpr
  rw [pow_add,mul_comm 4,pow_mul]
  unfold form at e
  have : 0<(2^a.size)^4 := by positivity
  norm_num at e ⊢
  omega

theorem exactBits {j : ℕ} (g : GoodGap j) (hj : 4≤j) :
    (value j).size=4*(2^(j/2)).size := by
  have a : 16≤2^j := Nat.pow_le_pow_right (by decide : 0<2) hj
  have e : 2*(j/2)=j := by unfold GoodGap at g;omega
  rw [Nat.size_pow,show 4*(j/2+1)=j*2+4 by omega]
  refine le_antisymm (Nat.size_le.mpr ?_) (Nat.lt_size.mpr ?_)
  · rw [pow_add,pow_mul,value];nlinarith
  · rw [pow_add,pow_mul,value];nlinarith

end Twin
end BitRace.NormOrbit

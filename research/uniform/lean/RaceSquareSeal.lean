import RaceSquareEnd
import RaceDuoPair

/-! 投影来源不受信任。独立核验两项辅助证据、顶式、乘积和有限整数排除。 -/
namespace BitRace.Square
variable {n A B h : ℕ}

theorem signs (odd : Odd A) (z : ZMod A) (neg : z^(2^h)= -1) :
    Signs (2^(h+1)) A := by
  intro f hf dv
  obtain ⟨i,e⟩ := (Nat.modEq_iff_dvd' hf.le).mp (Thirteen.auxiliary odd z neg f dv).symm
  have ip := Nat.pos_of_mul_pos_left (e ▸ (by omega : 0<f-1) : 0<2^(h+1)*i)
  refine ⟨i,ip,1,by rw [abs_one];exact_mod_cast ip,?_⟩
  rw [mul_comm (i:ℤ)]
  exact_mod_cast (by omega : f=2^(h+1)*i+1)

theorem scalar (big : 1<n) (mp : 3≤2^(h+1))
    (pa : 0<A) (pb : 0<B) (take : A*B ∣ n-1)
    (oa : Odd A) (ob : Odd B) (za : ZMod A) (zb : ZMod B)
    (ha : za^(2^h)= -1) (hb : zb^(2^h)= -1)
    (z : ZMod n) (top : z^(A*B)=1) (ne : (z^B-1)*(z^A-1)≠0)
    (clean : Clean n (2^(h+1))) : n.Prime := by
  have cop : (A*B).Coprime n := Nat.Coprime.of_dvd_left take (by
    have e : n-1+1=n := by omega
    nth_rw 2 [← e]
    simp)
  have first : (z^B-1)^2 ∣ z^B-1 := by
    have e : (z^B)^A=1 := by rw [←pow_mul,mul_comm,top]
    exact LucasIdeal.stable pa ((ZMod.isUnit_iff_coprime A n).mpr (Nat.Coprime.of_dvd_left
      (dvd_mul_right ..) cop)) e (one_pow A : (1:ZMod n)^A=1)
  have second : (z^A-1)^2 ∣ z^A-1 := by
    have e : (z^A)^B=1 := by rw [←pow_mul,top]
    exact LucasIdeal.stable pb ((ZMod.isUnit_iff_coprime B n).mpr (Nat.Coprime.of_dvd_left
      (dvd_mul_left ..) cop)) e (one_pow B : (1:ZMod n)^B=1)
  obtain ⟨r,pr,dv,ok⟩ := Duo.shared [z^B-1,z^A-1] id (by
    intro x hx; simp at hx;rcases hx with rfl|rfl
    · exact first
    · exact second) (by simpa using ne) big
  let : Fact r.Prime := ⟨pr⟩
  let f := ZMod.castHom dv (ZMod r)
  have p : 0<A*B := Nat.mul_pos pa pb
  have tp : f z^(A*B)=1 := by rw [←map_pow,top,map_one]
  have un : IsUnit (f z) := isUnit_of_dvd_unit (dvd_pow_self _ p.ne') (by rw [tp];exact isUnit_one)
  have dr := orderOf_dvd_of_pow_eq_one tp
  have lane : r ≡ 1 [MOD orderOf (f z)] :=
    Duo.aligned un ((ZMod.pow_card (f z)).trans (pow_one _).symm)
  have side : n ≡ 1 [MOD orderOf (f z)] := ((Nat.modEq_iff_dvd' big.le).mpr (dr.trans take)).symm
  apply sound big mp p pa pb dvd_rfl (signs oa za ha) (signs ob zb hb) pr dv dr
    (.inl lane) (.inl side) _ _ clean
  · rw [Nat.mul_div_cancel_left _ pa,orderOf_dvd_iff_pow_eq_one]
    have g : f (z^B-1) ≠ 0 := ok _ List.mem_cons_self
    rwa [map_sub,map_pow,map_one,sub_ne_zero] at g
  · rw [Nat.mul_div_cancel _ pb,orderOf_dvd_iff_pow_eq_one]
    have g : f (z^A-1) ≠ 0 := ok _ (by simp)
    rwa [map_sub,map_pow,map_one,sub_ne_zero] at g

end BitRace.Square

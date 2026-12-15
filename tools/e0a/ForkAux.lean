import ForkSize

/-! 分开核验两个辅助标量，再接双方向门。 -/
namespace BitRace.ForkGate
open BitRace.Hidden BitRace.TwinTrace BitRace.GaussGate

theorem positive {r t d : ℕ} (shape : r=t+1) (pos : 1<r) (odd : ¬2 ∣ r)
    (dv : (2^(d+2))^2 ∣ t) (small : t<(2^(d+2))^2*(2^(d+2)-1))
    (z : ZMod r) (top : z^(2^(d+1))= -1) : r.Prime := by
  apply plusEnd shape pos (Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) (by omega : 2≤d+2)) dv small
  intro q pr qd
  have : Fact q.Prime := ⟨pr⟩
  let f := ZMod.castHom qd (ZMod q)
  have ne : (-1:ZMod q)≠1 := by
    intro h
    have e : ((2:ℕ):ZMod q)=0 := by push_cast; linear_combination -h
    have a := (ZMod.natCast_eq_zero_iff 2 q).mp e
    exact odd (((Nat.dvd_prime Nat.prime_two).mp a |>.resolve_left pr.ne_one) ▸ qd)
  have hx := congrArg f top
  rw [map_pow,map_neg,map_one] at hx
  obtain ⟨e,_,ord⟩ := force (x:=f z) (s:=d+1) (C:=1) ne (by rwa [pow_one])
  have nz : f z≠0 := by
    intro h
    rw [h,zero_pow (by positivity)] at hx
    exact one_ne_zero (by linear_combination hx)
  have a := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ord] at a
  exact dvd_trans (dvd_mul_right _ e) a

theorem negative {p t d : ℕ} (shape : p+1=t) (pos : 1<p) (odd : ¬2 ∣ p)
    (dv : (2^(d+2))^2 ∣ t) (small : t<(2^(d+2))^2*(2^(d+2)-1))
    (ns : ∀ x : ℕ, t≠x^2) (y : ZMod p) (top : D y (2^d)=0) : p.Prime := by
  apply minusEnd shape pos (Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) (by omega : 2≤d+2)) dv small ns
  intro q pr qd
  have : Fact q.Prime := ⟨pr⟩
  let L := AlgebraicClosure (ZMod q)
  let f := ZMod.castHom qd (ZMod q)
  let g := algebraMap (ZMod q) L
  have two : (2:L)≠0 := by
    intro h
    have e : ((2:ℕ):L)=0 := by simpa using h
    have a := (CharP.cast_eq_zero_iff L q 2).mp e
    exact odd (((Nat.dvd_prime Nat.prime_two).mp a |>.resolve_left pr.ne_one) ▸ qd)
  have ne : (-1:L)≠1 := by intro h;exact two (by linear_combination -h)
  have hit := congrArg (g.comp f) top
  rw [(mapTrace _ _ _).1,map_zero] at hit
  have fixed : (g.comp f y)^q=g.comp f y := by
    change (g (f y))^q=g (f y)
    rw [←map_pow,ZMod.pow_card]
  obtain ⟨x,v,h,e⟩ := root (g.comp f y) two
  rw [← e] at fixed hit
  rw [zeroTrace h, mul_comm 2,←pow_succ] at hit
  obtain ⟨k,_,ord⟩ := force (x:=x) (s:=d+1) (C:=1) ne (by rwa [pow_one])
  have dir := sign h fixed
  rw [ord] at dir
  exact dir.imp (dvd_trans (dvd_mul_right _ k)) (dvd_trans (dvd_mul_right _ k))

end BitRace.ForkGate

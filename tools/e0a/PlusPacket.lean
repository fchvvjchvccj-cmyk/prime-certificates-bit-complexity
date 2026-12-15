import PlusProof
namespace BitRace.Plus

theorem sixth {R : Type*} [CommRing R] {h v : R} (e : h^4+1=h^2)
    (p : v=h ∨ v= -h ∨ v=h^3 ∨ v= -(h^3) ∨ v=h^3-h ∨ v= -(h^3-h)) :
    v^6= -1 := by
  have a : h^6= -1 := by linear_combination (h^2+1)*e
  have b : h^3-h=h^5 := by linear_combination -h*e
  rw [b] at p
  have c : (h^3)^6= -1 := by rw [←pow_mul,mul_comm,pow_mul,a];norm_num
  have d : (h^5)^6= -1 := by rw [←pow_mul,mul_comm,pow_mul,a];norm_num
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Even.neg_pow (by decide : Even 6),a,c,d]

theorem packet {n H m : ℕ} (h : H=3*4^(m+1)) (shape : n+H^2=H^4+1)
    (x : ZMod n) (p : let v := x^(4^m); let y : ZMod n := H
      v=y ∨ v= -y ∨ v=y^3 ∨ v= -(y^3) ∨ v=y^3-y ∨ v= -(y^3-y)) :
    n.Prime := by
  apply sound h shape x
  apply sixth _ p
  have e := congrArg (fun i : ℕ => (i:ZMod n)) shape
  push_cast at e
  simpa using e.symm

theorem scalar {n H : ℕ} (hp : H.Prime) (shape : n+H^2=H^4+1)
    (x : ZMod n) (ne : x≠1) (e : x^H=1) : n.Prime := by
  have lo := hp.two_le
  have pos : 0<n := by nlinarith [show 1≤H^2 by nlinarith]
  let : NeZero n := ⟨pos.ne'⟩
  have a : addOrderOf (x-1) ≠ 1 := by
    intro h
    have u := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf (x-1) ∣ 1 by rw [h])
    exact ne (sub_eq_zero.mp (by simpa using u : x-1=0))
  obtain ⟨q,qp,i⟩ := Nat.exists_prime_and_dvd a
  have d : q ∣ n := i.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))
  have : Fact q.Prime := ⟨qp⟩
  let f := ZMod.castHom d (ZMod q)
  have u : f x ≠ 1 := by
    intro no
    let t := ∑ j ∈ Finset.range H, x^j
    have z : t*(x-1)=0 := by unfold t; rw [geom_sum_mul,e,sub_self]
    have zero : f t=0 := by
      rw [←ZMod.natCast_zmod_val t,map_natCast,ZMod.natCast_eq_zero_iff]
      exact i.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,z]))
    simp [t,map_sum,no] at zero
    have dh := (ZMod.natCast_eq_zero_iff H q).mp zero
    have m := dvd_add d (dh.trans (dvd_pow_self H (by decide : 2≠0)))
    rw [shape] at m
    exact qp.not_dvd_one ((Nat.dvd_add_right (dh.trans (dvd_pow_self H (by decide : 4≠0)))).mp m)
  have w : f x ^H=1 := by rw [←map_pow,e,map_one]
  have nn : f x≠0 := by intro g;rw [g,zero_pow hp.ne_zero] at w;exact zero_ne_one w
  have : Fact H.Prime := ⟨hp⟩
  apply prime hp shape
  refine ⟨q,qp,d,?_⟩
  rw [←orderOf_eq_prime w u]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nn)
end BitRace.Plus

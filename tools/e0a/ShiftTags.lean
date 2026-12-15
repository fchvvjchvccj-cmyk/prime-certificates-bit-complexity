import ShiftOrbit
namespace BitRace.Shift

theorem select {n H : ℕ} (s : n+H^2=H^4+1) (x D : ZMod n) (ne : D≠0)
    (top : x^H=1) (S : Finset ℕ)
    (tags : ∀ j ∈ S, j ∣ H ∧ x^(H/j)-1 ∣ D) :
    ∃ q, ∃ h : q ∣ n, q.Prime ∧ ∀ j ∈ S, (ZMod.castHom h (ZMod q) x)^(H/j)≠1 := by
  let : NeZero n := ⟨by intro h; subst n; by_cases h : H=0; simp [h] at s; nlinarith [show 1≤H^2 by nlinarith]⟩
  have a : addOrderOf D ≠ 1 := by
    intro e
    exact ne (by simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf D ∣ 1 by rw [e])))
  obtain ⟨q,p,i⟩ := Nat.exists_prime_and_dvd a
  have d : q ∣ n := i.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))
  let f := ZMod.castHom d (ZMod q)
  refine ⟨q,d,p,?_⟩
  intro j hj no
  obtain ⟨div,c,hc⟩ := tags j hj
  let t := ∑ k ∈ Finset.range j, (x^(H/j))^k
  have z : t*D=0 := by
    rw [hc,←mul_assoc]
    unfold t
    rw [geom_sum_mul,←pow_mul,Nat.div_mul_cancel div,top,sub_self,zero_mul]
  have zero : f t=0 := by
    rw [←ZMod.natCast_zmod_val t,map_natCast,ZMod.natCast_eq_zero_iff]
    exact i.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,z]))
  change f x^(H/j)=1 at no
  simp [t,map_sum,no] at zero
  have dh := ((ZMod.natCast_eq_zero_iff j q).mp zero).trans div
  have m := dvd_add d (dh.trans (dvd_pow_self H (by decide : 2≠0)))
  rw [s] at m
  exact p.not_dvd_one ((Nat.dvd_add_right (dh.trans (dvd_pow_self H (by decide : 4≠0)))).mp m)

theorem allTags {n H t v j : ℕ} (s : n+H^2=H^4+1) (b : H=3*t^2)
    (et : 2 ∣ t) (factor : H=24*v) (vp : 0 < v)
    (clean : Plus.Clean H) (unit : Nat.Coprime 24 j) (x D : ZMod n)
    (hit : x^v=(Ray.root (t:ZMod n) H)^j) (ne : D≠0)
    (extra : ∀ l : ℕ, l.Prime → l ∣ H → 5≤l → x^(H/l)-1 ∣ D) : n.Prime := by
  have big : 2≤H := by omega
  have e := congrArg (fun i : ℕ => (i:ZMod n)) s
  push_cast at e
  simp only [ZMod.natCast_self,zero_add] at e
  have h : (H:ZMod n)=3*(t:ZMod n)^2 := by rw [b];push_cast;rfl
  have top : x^H=1 := by
    rw [factor,mul_comm 24 v,pow_mul,hit,←pow_mul,mul_comm j,pow_mul,show 24=12*2 by decide,pow_mul,
      (Ray.sparse e.symm h).2.2.2.2.2]
    simp
  let S := (Finset.range (H+1)).filter (fun i => Nat.Prime i ∧ i ∣ H ∧ 5 ≤ i)
  obtain ⟨q,d,p,good⟩ := select s x D ne top S (by
    intro l hl
    obtain ⟨_,a,c,f⟩ := Finset.mem_filter.mp hl
    exact ⟨c,extra l a c f⟩)
  let y := ZMod.castHom d (ZMod q) x
  have eq : y^v=(Ray.root (t:ZMod q) H)^j := by
    simpa only [y,Ray.root,map_pow,map_mul,map_sub,map_ofNat,map_natCast] using
      congrArg (ZMod.castHom d (ZMod q)) hit
  have ord : orderOf (y^v)=24 := by
    have jn : j≠0 := by intro h;rw [h] at unit;revert unit;decide
    rw [eq,orderOf_pow' _ jn,Ray.localOrder p d s b et,unit.gcd_eq_one,Nat.div_one]
  have tt : y^H=1 := by unfold y;rw [←map_pow,top,map_one]
  have o : orderOf y=H := by
    obtain ⟨k,hk⟩ := orderOf_dvd_of_pow_eq_one tt
    by_cases a : k=1
    · rw [hk,a,mul_one]
    obtain ⟨l,pl,dl⟩ := Nat.exists_prime_and_dvd a
    have ll : l ∣ H := by rw [hk];exact dvd_mul_of_dvd_right dl _
    have small : y^(H/l)=1 := by
      obtain ⟨u,hu⟩ := dl
      rw [hk,hu,mul_left_comm,Nat.mul_div_cancel_left _ pl.pos,pow_mul,pow_orderOf_eq_one,one_pow]
    by_cases r : 5≤l
    · exact False.elim (good l (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) ll)),pl,ll,r⟩) small)
    have hp : l ∣ 24 := by interval_cases l <;> revert pl <;> decide
    have u : orderOf (y^v) ∣ 24/l := orderOf_dvd_of_pow_eq_one (by
      rw [←pow_mul,←Nat.mul_div_assoc v hp,mul_comm v,←factor,small])
    rw [ord] at u
    exfalso
    interval_cases l <;> revert pl u <;> decide
  have : Fact q.Prime := ⟨p⟩
  have nz : y≠0 := by intro a;rw [a,zero_pow (by omega)] at tt;exact zero_ne_one tt
  apply Plus.gate big s clean
  refine ⟨q,p,d,?_⟩
  rw [←o]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
end BitRace.Shift

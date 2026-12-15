import PlusClean
namespace BitRace.Plus

theorem binary {q : ℕ} [Fact q.Prime] {x : ZMod q} (u : (-1:ZMod q)≠1)
    {j : ℕ} (e : x^(2^j)= -1) : 2^(j+1) ∣ q-1 := by
  have z : x^(2^(j+1))=1 := by rw [pow_succ,pow_mul,e];ring
  have ne : x≠0 := by
    intro h
    rw [h,zero_pow (by positivity)] at z
    exact zero_ne_one z
  obtain ⟨a,l,t⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one z)
  have eq : a=j+1 := by
    by_contra bad
    have d : orderOf x ∣ 2^j := t.symm ▸ (pow_dvd_pow 2 (by omega : a≤j))
    exact u (e.symm.trans (orderOf_dvd_iff_pow_eq_one.mp d))
  rw [←eq,←t]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ne)

theorem third {q : ℕ} [Fact q.Prime] {y : ZMod q} (z : y^4+1=y^2)
    (u : (3:ZMod q)≠0) : 3 ∣ q-1 := by
  have v : (-y^2)^3=1 := by linear_combination -(y^2+1)*z
  have ne : -y^2≠1 := by
    intro b
    apply u
    linear_combination z+(y^2-2)*b
  have nn : -y^2≠0 := by intro h;rw [h] at v;norm_num at v
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [←orderOf_eq_prime v ne]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nn)

theorem sound {n H m : ℕ} (h : H=3*4^(m+1)) (shape : n+H^2=H^4+1)
    (x : ZMod n) (hit : (x^(4^m))^6= -1) : n.Prime := by
  have v : 4≤H := by rw [h,pow_succ];nlinarith [show 0<4^m by positivity]
  have c : n=H^2*(H^2-1)+1 := by
    have e : H^2-1+1=H^2 := Nat.sub_add_cancel (by nlinarith)
    nlinarith [congrArg (H^2*·) e]
  have big : 1<n := by rw [c];nlinarith [show 2≤H^2 by nlinarith]
  let q := n.minFac
  have qp : q.Prime := Nat.minFac_prime (by omega)
  have d : q ∣ n := Nat.minFac_dvd n
  have : Fact q.Prime := ⟨qp⟩
  have hn : ¬q ∣ H := by
    intro e
    have a := dvd_mul_of_dvd_left (dvd_pow_self H (by decide : 2≠0)) (H^2-1)
    rw [c] at d
    exact qp.not_dvd_one ((Nat.dvd_add_right (e.trans a)).mp d)
  have y : (H:ZMod q)^4+1=(H:ZMod q)^2 := by
    have a := congrArg (fun i : ℕ => (i:ZMod q)) shape
    push_cast at a
    rw [(ZMod.natCast_eq_zero_iff n q).mpr d,zero_add] at a
    exact a.symm
  have u : (3:ZMod q)≠0 := by
    intro e
    have : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa)
    exact hn (h.symm ▸ this.trans (dvd_mul_right 3 _))
  have b : (-1:ZMod q)≠1 := by
    intro e
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by push_cast;linear_combination -e)
    apply hn
    rw [h,pow_succ]
    exact this.trans (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by decide : 2 ∣ 4) _) _)
  have a := congrArg (ZMod.castHom d (ZMod q)) hit
  rw [map_pow,map_pow,map_neg,map_one,←pow_mul,show 4^m*6=3*2^(2*m+1) by rw [pow_succ,pow_mul];ring,
      pow_mul] at a
  have g := binary b a
  rw [show 2*m+1+1=2*(m+1) by omega,pow_mul] at g
  apply gate (by omega) shape (h.symm ▸ smooth m)
  refine ⟨q,qp,d,?_⟩
  rw [h]
  exact (show Nat.Coprime 3 4 by decide).pow_right (m+1) |>.mul_dvd_of_dvd_of_dvd (third y u) g
end BitRace.Plus

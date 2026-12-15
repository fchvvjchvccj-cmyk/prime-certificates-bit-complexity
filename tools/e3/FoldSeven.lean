import tools.e3.FoldShort
namespace BitRace.Fold
theorem seven {n p j d : ℕ} (pr : p.Prime) (po : Odd p) (hp : 1<2^j)
    (big : 1<n) (form : n=1+2^j*p*d) (size : n<(2^j*p+1)^2)
    (x : ZMod n) (ok : (x^p)^(2^j/2)= -1) (diff : x^(2^j)≠1) : n.Prime := by
  have ev : Even (2^j : ℕ) := even_iff_two_dvd.mpr
    (dvd_pow_self _ (by intro h;rw [h,pow_zero] at hp;omega))
  have odd : Odd n := by rw [form,add_comm];exact ((ev.mul_right p).mul_right d).add_one
  have co : p.Coprime n := by
    rw [form,mul_comm (2^j) p,mul_assoc]
    exact ((Nat.coprime_add_mul_left_left _ _ _).mpr (by simp)).symm
  have top : (x^(2^j))^p=1 := by
    have h := Nat.even_iff.mp ev
    rw [← pow_mul,mul_comm,pow_mul,show 2^j=2^j/2*2 by omega,pow_mul,ok];norm_num
  obtain ⟨q,pq,dv,ne⟩ := visible big pr.pos co top diff
  have prq := pq
  have dir : 2^j ∣ q-1 := by
    let : Fact q.Prime := ⟨prq⟩
    have u : (ZMod.castHom dv (ZMod q) (x^p))^(2^j/2)= -1 := by
      simpa only [map_pow,map_neg,map_one] using congrArg (ZMod.castHom dv (ZMod q)) ok
    have ne : (-1:ZMod q) ≠ 1 := by
      intro h
      have a : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by push_cast;linear_combination -h)
      have l := (Nat.prime_dvd_prime_iff_eq prq Nat.prime_two).mp a
      subst q
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dv)
    have nz : ZMod.castHom dv (ZMod q) (x^p) ≠ 0 := by
      intro z
      rw [z,zero_pow (by omega : 2^j/2≠0)] at u
      exact neg_ne_zero.mpr one_ne_zero u.symm
    obtain ⟨_,f⟩ := Twin.full_two (by omega : 0<2^j) ev ne u
    have g := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2^j≠0)).mp (dvd_refl (2^j))
    rw [← f] at g
    exact ((pow_dvd_pow 2 g).trans (Nat.ordProj_dvd _ _)).trans (ZMod.orderOf_dvd_card_sub_one nz)

  let : Fact q.Prime := ⟨pq⟩
  let y := ZMod.castHom dv (ZMod q) (x^(2^j))
  have yt : y^p=1 := by unfold y;rw [← map_pow,top,map_one]
  have nz : y≠0 := by intro h;rw [h,zero_pow pr.ne_zero] at yt;exact zero_ne_one yt
  have op : orderOf y=p := by
    rcases pr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one yt) with h|h
    · have g := pow_orderOf_eq_one y
      rw [h,pow_one] at g
      exact (ne g).elim
    exact h
  have dq := ((Nat.coprime_two_left.mpr po).pow_left j).mul_dvd_of_dvd_of_dvd dir
    (show p ∣ q-1 by rw [← op];exact ZMod.orderOf_dvd_card_sub_one nz)
  by_contra bad
  obtain ⟨r,s,rp,rs,prod⟩ := product big pq dv bad dq (by rw [form];simp)
  apply (not_le.mpr size)
  rw [prod,pow_two,add_comm (2^j*p)]
  exact Nat.mul_le_mul (Nat.add_le_add_left (le_mul_of_one_le_right (Nat.zero_le _) rp) _)
    (Nat.add_le_add_left (le_mul_of_one_le_right (Nat.zero_le _) (rp.trans rs)) _)
end BitRace.Fold

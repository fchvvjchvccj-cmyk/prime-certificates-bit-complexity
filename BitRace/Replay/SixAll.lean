import BitRace.Replay.SixJob

/-! 跨到后继判据需要所有素因子的同余。此处不限制 p 是否小于平方根。 -/

namespace BitRace.ShortOrder.Prefix.Reuse.Sixth

open EF.Criterion

variable {n p a e q h j : ℕ}

theorem all_q (hn : 1 < n) (hq : q.Prime) (div : q^e ∣ n-1)
    (main : (a : ZMod n)^(n-1) = 1) (diff : IsUnit ((a : ZMod n)^((n-1)/q)-1))
    (hp : p.Prime) (dv : p ∣ n) : q^e ∣ p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have unit : (a : ZMod p)^(n-1) = 1 :=
    power_one_iff.mpr ((power_one_iff.mp main).of_dvd dv)
  have nz : (a : ZMod p) ≠ 0 := by
    intro hv
    rw [hv,zero_pow (by omega)] at unit
    exact zero_ne_one unit
  obtain ⟨k,hk⟩ := orderOf_dvd_of_pow_eq_one unit
  have cp : q.Coprime k := by
    apply hq.coprime_iff_not_dvd.mpr
    rintro ⟨v,hv⟩
    have eq : (n-1)/q = orderOf (a : ZMod p)*v := by
      rw [hk,hv,mul_left_comm,Nat.mul_div_cancel_left _ hq.pos]
    have bad := diff.map (ZMod.castHom dv (ZMod p))
    rw [map_sub,map_pow,map_natCast,map_one,eq,pow_mul,pow_orderOf_eq_one,one_pow,sub_self] at bad
    exact bad.ne_zero rfl
  rw [hk] at div
  exact ((cp.pow_left _).dvd_of_dvd_mul_right div).trans
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))

theorem all_three (hn : 1 < n) (eq : n-1 = 6*h) (dv : 3^j ∣ n-1)
    (root : ((a : ZMod n)^h)^2+(a : ZMod n)^h+1=0 ∨ ((a : ZMod n)^h)^2+1=(a : ZMod n)^h)
    (hp : p.Prime) (hd : p ∣ n) : 3^j ∣ p-1 := by
  refine all_q (a := a) hn Nat.prime_three dv ?_ ?_ hp hd
  · rw [eq,show 6*h = h*3*2 by ring,pow_mul,pow_mul]
    rcases root with pos | neg
    · rw [(plus eq hn pos).1,one_pow]
    · rw [(minus eq hn neg).1];norm_num
  · rw [show (n-1)/3 = h*2 by omega,pow_mul]
    rcases root with pos | neg
    · obtain ⟨c,u⟩ := plus eq hn pos
      apply isUnit_of_dvd_unit _ u
      refine ⟨((a:ZMod n)^h)^2+1,?_⟩
      linear_combination -((a:ZMod n)^h)*c
    · exact (minus eq hn neg).2

end BitRace.ShortOrder.Prefix.Reuse.Sixth

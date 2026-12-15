import tools.e3.FoldLocal
import tools.e3.CrushLocal
namespace BitRace.Fold

theorem power {n C j t : ℕ} (big : 1<n) (cb : 1<C) (odd : Odd n) (oc : Odd C)
    (ac : n=1+2^j*C) (aux : C=1+2^j*t)
    (main : (3:ZMod n)^((n-1)/2)= -1) (miss : (3:ZMod n)^C≠3)
    (neg : (3:ZMod C)^((C-1)/2)= -1) :
    ∃ q e : ℕ, q.Prime ∧ q ∣ n ∧ 1<e ∧ e ∣ C ∧ e ≡ 1 [MOD 2^j] ∧
      2^j*e ∣ q-1 ∧ 2^j*e ∣ n-1 := by
  have co : C.Coprime n := by
    rw [ac,mul_comm];exact (Nat.coprime_add_mul_left_left _ _ _).mpr (by simp) |>.symm
  have nn : n-1=2^j*C := by omega
  have cc : C-1=2^j*t := by omega
  have top : (3:ZMod n)^(2^j*C)=1 := by
    have h := Nat.odd_iff.mp odd
    rw [← nn,show n-1=(n-1)/2*2 by omega,pow_mul,main];norm_num
  have drop : (3:ZMod n)^(2^j) ≠ 1 := by
    intro eq
    apply miss
    rw [aux,pow_add,pow_one,pow_mul,eq,one_pow,mul_one]
  have top' : ((3:ZMod n)^(2^j))^C=1 := by rw [← pow_mul,top]
  obtain ⟨q,pr,dv,ne⟩ := visible big (by omega) co top' drop
  let : Fact q.Prime := ⟨pr⟩
  have dir := direction odd big main (by rw [nn];simp : 2^j ∣ n-1) pr dv
  have a : (3:ZMod q)^(2^j*C)=1 := by
    simpa only [map_pow,map_ofNat,map_one] using congrArg (ZMod.castHom dv (ZMod q)) top
  rw [map_pow,map_ofNat] at ne
  obtain ⟨e,ee,ec,eo⟩ := Crush.residual (by positivity) a ne (by omega)
  have nz : (3:ZMod q)≠0 := by
    intro z
    rw [z,zero_pow (by positivity : 2^j*C≠0)] at a
    exact zero_ne_one a
  have ce := (Nat.coprime_two_left.mpr oc).pow_left j |>.of_dvd_right ec
  have en : e ≡ 1 [MOD 2^j] := by
    apply Crush.inherits (by omega : 0<C) _ ec
    intro p hp pd
    exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr
      (direction oc cb neg (by rw [cc];simp) hp pd)).symm
  exact ⟨q,e,pr,dv,ee,ec,en,ce.mul_dvd_of_dvd_of_dvd dir
    (eo.trans (ZMod.orderOf_dvd_card_sub_one nz)),by rw [nn];exact Nat.mul_dvd_mul_left _ ec⟩
end BitRace.Fold

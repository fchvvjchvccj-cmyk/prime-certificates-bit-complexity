import tools.e3.TwinLocal
import tools.e3.CrushCore

namespace BitRace.Crush
variable {P m k r : ℕ}

theorem aux (odd : Odd m) (size : 1 < m) (len : m=2*k+1)
    (pw : (5:ZMod m)^k = -1) (j : ℕ) (dv : 2^j ∣ m-1)
    (pr : r.Prime) (rm : r ∣ m) : r ≡ 1 [MOD 2^j] := by
  let : Fact r.Prime := ⟨pr⟩
  have u : (5:ZMod r)^k = -1 := by
    simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg (ZMod.castHom rm (ZMod r)) pw
  have ne : (-1:ZMod r) ≠ 1 := by
    intro h
    have a : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by push_cast;linear_combination -h)
    have l := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp a
    subst r
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr rm)
  have nz : (5:ZMod r)≠0 := by
    intro z
    rw [z,zero_pow (by omega : k≠0)] at u
    exact neg_ne_zero.mpr one_ne_zero u.symm
  have e : (m-1)/2=k := by omega
  rw [← e] at u
  obtain ⟨_,f⟩ := Twin.full_two (by omega : 0 < m-1) (Nat.even_iff.mpr (by omega)) ne u
  have g := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : m-1≠0)).mp dv
  rw [← f] at g
  have d := (pow_dvd_pow 2 g).trans (Nat.ordProj_dvd _ _)
  exact ((Nat.modEq_iff_dvd' pr.one_lt.le).mpr (d.trans (ZMod.orderOf_dvd_card_sub_one nz))).symm

theorem oddPair {e d n : ℕ} (o : Odd e) (en : e ∣ n-1) (dn : d ∣ n+1)
    (b : 1<n) : e.Coprime d := by
  apply Nat.coprime_of_dvd
  intro q pr a h
  have g := Nat.dvd_sub (h.trans dn) (a.trans en)
  rw [show n+1-(n-1)=2 by omega] at g
  have k := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp g
  subst q
  exact Nat.not_even_iff_odd.mpr o (even_iff_two_dvd.mpr a)

end BitRace.Crush

import LucasCoordinate
import tools.e3.CrushAux
namespace BitRace.Fold
variable {n C P q j : ℕ}

theorem visible (big : 1<n) (pos : 0<C) (co : C.Coprime n)
    {x : ZMod n} (top : x^C=1) (diff : x≠1) :
    ∃ q : ℕ, q.Prime ∧ ∃ dv : q ∣ n, ZMod.castHom dv (ZMod q) x ≠ 1 := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨b,h⟩ := LucasIdeal.stable pos ((ZMod.isUnit_iff_coprime C n).mpr co) top
    (one_pow C : (1:ZMod n)^C=1)
  let y := 1-(x-1)*b
  have z : (x-1)*y=0 := by unfold y;linear_combination h
  have g : y.val.gcd n ≠ 1 := by
    intro r
    have u : IsUnit y := by
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime y.val n).mpr r
    exact diff (sub_eq_zero.mp (u.mul_right_cancel (by rw [z,zero_mul])))
  obtain ⟨q,pr,d⟩ := Nat.exists_prime_and_dvd g
  have dv := d.trans (Nat.gcd_dvd_right _ _)
  let : Fact q.Prime := ⟨pr⟩
  let f := ZMod.castHom dv (ZMod q)
  refine ⟨q,pr,dv,?_⟩
  intro eq
  have h0 : f y = 0 := by
    have a := (ZMod.natCast_eq_zero_iff y.val q).mpr (d.trans (Nat.gcd_dvd_left _ _))
    rw [← ZMod.natCast_zmod_val y,map_natCast,a]
  change f x = 1 at eq
  simp [y,eq] at h0

theorem direction {M : ℕ} (odd : Odd M) (big : 1<M)
    (pow : (3:ZMod M)^((M-1)/2)= -1) (dv : 2^j ∣ M-1)
    (pr : q.Prime) (qm : q ∣ M) : 2^j ∣ q-1 := by
  let : Fact q.Prime := ⟨pr⟩
  have u : (3:ZMod q)^((M-1)/2) = -1 := by
    simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg (ZMod.castHom qm (ZMod q)) pow
  have ne : (-1:ZMod q) ≠ 1 := by
    intro h
    have a : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by push_cast;linear_combination -h)
    have l := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp a
    subst q
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr qm)
  have ev : Even (M-1) := by obtain ⟨k,hk⟩ := odd; exact ⟨k,by omega⟩
  have nz : (3:ZMod q)≠0 := by
    intro z
    have := Nat.even_iff.mp ev
    rw [z,zero_pow (by omega : (M-1)/2≠0)] at u
    exact neg_ne_zero.mpr one_ne_zero u.symm
  obtain ⟨_,f⟩ := Twin.full_two (by omega : 0 < M-1) ev ne u
  have g := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : M-1≠0)).mp dv
  rw [← f] at g
  exact ((pow_dvd_pow 2 g).trans (Nat.ordProj_dvd _ _)).trans (ZMod.orderOf_dvd_card_sub_one nz)
end BitRace.Fold

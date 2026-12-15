import RaceCreditReplay
import RaceStreamSupply

/-! 用 Lucas 迹提供奇素模数的局部约束。根和 Frobenius 只在证明中出现。
    这里要求迹与二之差可逆，防止某个素因子上的根退化为一。 -/
namespace BitRace.OrbitEnd.Credit
open PlusTrace

def Trace (n h a : ℕ) :=
  2<a ∧ (a-2).Coprime n ∧ (pair (a:ZMod n) h).1=2

variable {p n a h : ℕ}

theorem sign (hp : p.Prime) (odd : 2<p) (dv : p ∣ n) (hh : h.Prime)
    (valid : Trace n h a) : h ∣ p-1 ∨ h ∣ p+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let L := AlgebraicClosure (ZMod p)
  let A := (a:L)
  have h₂ : (2:L)≠0 := by
    rw [←Nat.cast_ofNat (R:=L) (n:=2),Ne,CharP.cast_eq_zero_iff L p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) odd
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (A^2-4) (by decide : 0<2)
  let x := (A+r)/2
  let y := (A-r)/2
  have prod : x*y=1 := by unfold x y;field_simp;linear_combination -hr
  have sum : x+y=A := by unfold x y;field_simp;ring
  have nz := left_ne_zero_of_mul_eq_one prod
  have ne : x≠1 := by
    intro he
    have hy : y=1 := by simpa [he] using prod
    have ha : A=2 := by rw [←sum,he,hy];norm_num
    have hd : p ∣ a-2 := by
      rw [←CharP.cast_eq_zero_iff L p,Nat.cast_sub valid.1.le,Nat.cast_ofNat]
      exact sub_eq_zero.mpr ha
    exact hp.not_dvd_one (valid.2.1.gcd_eq_one ▸ Nat.dvd_gcd hd dv)
  have hx : x^h=1 := by
    let f := (algebraMap (ZMod p) L).comp (ZMod.castHom dv (ZMod p))
    have hm := (pair_map f (a:ZMod n) h).1
    rw [valid.2.2,map_ofNat,map_natCast] at hm
    have hc : (pair A h).1=2 := hm.symm
    rw [←sum,pair_eq prod] at hc
    change x^h+y^h=2 at hc
    have hu : x^h*y^h=1 := by rw [←mul_pow,prod,one_pow]
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination x^h*hc - hu
  have ord : orderOf x=h :=
    (hh.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hx)).resolve_left
      (fun e => ne (orderOf_eq_one_iff.mp e))
  have hf : A^p=A := by
    have hi := congrArg (algebraMap (ZMod p) L) (ZMod.pow_card (a:ZMod p))
    simpa only [map_pow,map_natCast] using hi
  rw [←sum,add_pow_char] at hf
  have hv : x^p*y^p=1 := by rw [←mul_pow,prod,one_pow]
  have cases' : (x^p-x)*(x^p-y)=0 := by linear_combination x^p*hf - hv + prod
  rw [←ord]
  rcases mul_eq_zero.mp cases' with e|e
  · left
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ nz
    rw [←pow_succ,Nat.sub_add_cancel hp.one_lt.le,one_mul]
    exact sub_eq_zero.mp e
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ,sub_eq_zero.mp e,mul_comm,prod]

theorem constrain (odd : n%2=1) (hh : h.Prime) (big : 2<h) (modulus : h ∣ n+1)
    (valid : Trace n h a) : Restriction n h := by
  have cp : n.Coprime h := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).of_dvd_right modulus
  have len : 1<orderOf (n:ZMod h) := by
    have hl := OrbitEnd.live hh.one_lt cp
    by_contra! he
    have hu : (n:ZMod h)=1 := orderOf_eq_one_iff.mp (by omega)
    have hz : h ∣ 2 := by
      have hx := (ZMod.natCast_eq_zero_iff (n+1) h).mpr modulus
      rw [Nat.cast_add,hu,Nat.cast_one] at hx
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa only [one_add_one_eq_two,Nat.cast_ofNat] using hx
    exact Nat.not_dvd_of_pos_of_lt (by decide) big hz
  refine ⟨hh.one_lt,cp,?_⟩
  intro p hp hd
  have hp2 : 2<p := by
    have := hp.two_le
    by_contra! he
    have hz : 2 ∣ n := (show p=2 by omega) ▸ hd
    omega
  rcases sign hp hp2 hd hh valid with h₁|h₂
  · exact ⟨0,by omega,by rw [pow_zero];exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr h₁).symm⟩
  refine ⟨1,len,?_⟩
  rw [pow_one]
  apply Nat.ModEq.add_right_cancel' 1
  exact (Nat.modEq_zero_iff_dvd.mpr h₂).trans (Nat.modEq_zero_iff_dvd.mpr modulus).symm

end BitRace.OrbitEnd.Credit

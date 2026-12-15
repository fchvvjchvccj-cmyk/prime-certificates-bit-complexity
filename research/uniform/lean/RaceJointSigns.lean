import RaceJointOrder

/-! 同一对互逆根给出整个复合阶的同一符号。 -/
namespace BitRace.OrbitEnd.Joint
open PlusTrace

theorem localSign {n h a p : ℕ} {mods : List ℕ} (oddN : n%2=1)
    (hp : p.Prime) (dv : p ∣ n) (prodH : mods.prod=h) (fac : ∀ u ∈ mods, Nat.Prime u)
    (eq : (pair (a:ZMod n) h).1=2)
    (ok : ∀ u ∈ mods, ZMod.castHom dv (ZMod p) (delta n h a u)≠0) :
    h ∣ p-1 ∨ h ∣ p+1 := by
  have odd := oddPrime oddN hp dv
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
  have hx : x^h=1 := by
    let f := (algebraMap (ZMod p) L).comp (ZMod.castHom dv (ZMod p))
    have hm := (pair_map f (a:ZMod n) h).1
    rw [eq,map_ofNat,map_natCast] at hm
    have hc : (pair A h).1=2 := hm.symm
    rw [←sum,pair_eq prod] at hc
    change x^h+y^h=2 at hc
    have hu : x^h*y^h=1 := by rw [←mul_pow,prod,one_pow]
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination x^h*hc - hu
  have ord : orderOf x=h := by
    refine exactOrder hx prodH fac ?_
    intro u hu he
    have hy : y^(h/u)=1 := by
      have hxy : x^(h/u)*y^(h/u)=1 := by rw [←mul_pow,prod,one_pow]
      simpa only [he,one_mul] using hxy
    let f := (algebraMap (ZMod p) L).comp (ZMod.castHom dv (ZMod p))
    have ne : f (delta n h a u)≠0 :=
      (map_ne_zero (algebraMap (ZMod p) L)).mpr (ok u hu)
    apply ne
    rw [delta,map_sub,map_ofNat,(pair_map f (a:ZMod n) (h/u)).1,map_natCast]
    change (pair A (h/u)).1-2=0
    rw [←sum,pair_eq prod]
    change x^(h/u)+y^(h/u)-2=0
    rw [he,hy]
    norm_num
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

theorem signs {n h a : ℕ} {mods : List ℕ} (oddN : n%2=1) (valid : Full n h a mods) :
    Signs n h := by
  obtain ⟨_,prodH,fac,eq,unit⟩ := valid
  intro p hp dv
  let : Fact p.Prime := ⟨hp⟩
  exact localSign oddN hp dv prodH fac eq fun u hu =>
    ((eachUnit unit u hu).map (ZMod.castHom dv (ZMod p))).ne_zero

end BitRace.OrbitEnd.Joint

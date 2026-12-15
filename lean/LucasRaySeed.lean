import LucasTwist

/-! 用两个特征分量确定六次幂的方向，两个余类都在代数闭包内核验。 -/
namespace LucasPeriods
open LucasRay
variable {K : Type} [Field K] {p k : ℕ}

theorem combine {w v a b g h d : K} (m : w*v=1) (s : w+v= -1)
    (six : p+1=6*k) (non : (13:K)≠0)
    (ab : a*b=13) (ap : a^p=b)
    (dd : d^2=13) (dp : d^p= -d)
    (gh : g*h=13) (gg : g^2=a*h) (hh : h^2=b*g)
    (gp : g^p=w*h) (hp : h^p=v*g) :
    a^k+w*b^k=0 := by
  have bn : b≠0 := right_ne_zero_of_mul (show a*b≠0 by rw [ab];exact non)
  have gn : g≠0 := left_ne_zero_of_mul (show g*h≠0 by rw [gh];exact non)
  have hn : h≠0 := right_ne_zero_of_mul (show g*h≠0 by rw [gh];exact non)
  have wn := left_ne_zero_of_mul_eq_one m
  have vn := right_ne_zero_of_mul_eq_one m
  have quad : (a/b)^(3*k)= -1 := by
    have e : a/b=a^2/13 := by rw [←ab];field_simp
    rw [e,div_pow,←pow_mul,show 2*(3*k)=p+1 by omega,pow_succ,ap,←dd,←pow_mul,
        show 2*(3*k)=p+1 by omega,pow_succ,dp,neg_mul,←sq,dd,div_eq_iff (neg_ne_zero.mpr non)]
    linear_combination ab
  have cube : (a/b)^(2*k)=v := by
    have e : (g/h)^3=a/b := by
      rw [div_pow,show g^3=g^2*g by ring,show h^3=h^2*h by ring,gg,hh]
      field_simp
    rw [←e,←pow_mul,show 3*(2*k)=p+1 by omega,pow_succ,div_pow,gp,hp]
    have vv : v^2=w := by linear_combination v*s-m-s
    field_simp
    linear_combination -vv
  rw [show 3*k=k+2*k by omega,pow_add,cube] at quad
  have done : (a/b)^k= -w := by
    apply mul_right_cancel₀ vn
    rw [quad,neg_mul,m]
  rw [div_pow,div_eq_iff (pow_ne_zero k bn)] at done
  linear_combination done

variable [Fact p.Prime] [CharP K p]

theorem positive [IsAlgClosed K] (six : p+1=6*k) (q : p%13=11 ∨ p%13=6) :
    seq (-5:K) 13 (if p%13=11 then -7 else 2) k=0 := by
  have thirteen : (13:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=13),Ne,CharP.cast_eq_zero_iff K p]
    intro h
    have t := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide)).mp h
    rw [t] at q
    norm_num at q
  have two : (2:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=2),Ne,CharP.cast_eq_zero_iff K p]
    intro h
    have t := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide)).mp h
    rw [t] at q
    norm_num at q
  let : NeZero (13:K) := ⟨thirteen⟩
  obtain ⟨r,hr⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 13
  obtain ⟨w,v,m,e⟩ := LucasBraid.roots two (-1:K)
  have s := e.symm
  have ww : w^2=v := by linear_combination w*s-m-s
  have vv : v^2=w := by linear_combination v*s-m-s
  have wp : w^p=v := by
    rw [pow_eq_pow_of_modEq (show p ≡ 2 [MOD 3] by unfold Nat.ModEq;omega)
      (show w^3=1 by rw [show w^3=w^2*w by ring,ww,mul_comm,m]),ww]
  have vp : v^p=w := by
    rw [pow_eq_pow_of_modEq (show p ≡ 2 [MOD 3] by unfold Nat.ModEq;omega)
      (show v^3=1 by rw [show v^3=v^2*v by ring,vv,m]),vv]
  have ab : J w*J v=13 := by unfold J;linear_combination 12*s+9*m
  have ap : J w ^ p=J v := by
    rw [←frobenius_def p];unfold J;simp only [map_sub,map_neg,map_ofNat,map_mul,frobenius_def,wp]
  have bp : J v ^ p=J w := by
    rw [←frobenius_def p];unfold J;simp only [map_sub,map_neg,map_ofNat,map_mul,frobenius_def,vp]
  obtain ⟨gh,gg⟩ := jacobi hr m s
  have hh := (jacobi hr (show v*w=1 by rw [mul_comm,m]) (show v+w= -1 by rw [add_comm,s])).2
  have dd := (periods hr).2.1
  obtain ⟨dp,gp,hp⟩ := twist hr m s wp vp q
  apply mul_left_cancel₀ (show 1+w≠0 by
    have a : 1+w= -v := by linear_combination s
    rw [a];exact neg_ne_zero.mpr (right_ne_zero_of_mul_eq_one m))
  rw [mul_zero]
  split
  · next t =>
      rw [ite_eq_left t] at gp
      rw [ite_eq_left t] at hp
      rw [←leftSeed,eval w v m s]
      change (-4+ -3*w)^k+w*(-4+ -3*v)^k=0
      simp only [neg_mul,←sub_eq_add_neg]
      exact combine m s six thirteen ab ap dd dp gh gg hh gp hp
  next t =>
    rw [ite_eq_right t] at gp
    rw [ite_eq_right t] at hp
    rw [←rightSeed,eval w v m s,show -1+3*w=J v by unfold J;linear_combination 3*s,
      show -1+3*v=J w by unfold J;linear_combination 3*s]
    exact combine m s six thirteen (by rw [mul_comm];exact ab) bp dd dp
      (by rw [mul_comm];exact gh) hh gg hp gp

end LucasPeriods

import LucasDeltaOrder
/-! 指数只要求为奇数。两个局部见证和实际奇次幂均无需交付。 -/
namespace LucasDeltaLift
open LucasDelta LucasDeltaOrder LucasNormTwo BitRace.Hidden
variable {E : Type} [Field E] {p n L j s k t a b : ℕ}

theorem twist [Fact p.Prime] [CharP E p] (two : (2:E)≠0) (th : (3:E)≠0)
    {U V c : E} (fu : U^p=U) (fv : V^p=V) (sq : c^2=3) (nm : U^2-3*V^2= -2)
    (od : Odd j) (ord : orderOf (((U+V*c)/(U-V*c))^j)=L)
    (pos : 0<L) (eight : 8 ∣ L) (le : p≤n) (con : n ≡ 1 [MOD 3])
    (cp : Nat.Coprime 3 L) (shape : ∃ r, n+1=L*(2*r+1)) :
    p ≡ 1 [MOD 6*L] ∨ p ≡ n [MOD 6*L] := by
  obtain ⟨i,rfl⟩ := od
  let u := U+V*c
  let v := U-V*c
  let z := u/v
  have h : u*v= -2 := (trace two sq nm).1
  have ab : (u*z^i)*(v*(z⁻¹)^i)= -2 := by
    rw [mul_mul_mul_comm,←mul_pow,show z*z⁻¹=1 by unfold z;rw [inv_div];exact (trace two sq nm).2.1,one_pow,mul_one,h]
  have step : orderOf (u*z^i/(v*(z⁻¹)^i))=L := by
    rw [mul_div_mul_comm,←div_pow,div_inv_eq_mul,←pow_two z,←pow_mul,mul_comm,←pow_succ]
    exact ord
  have eq : (c^p)^2=c^2 := by
    rw [pow_right_comm,sq,show (3:E)=1+1+1 by ring,add_pow_char,add_pow_char,one_pow]
  have dir := fixed two th ab sq (p:=p) (by
    have gu : u^p=U+V*c^p := by unfold u;rw [add_pow_char,mul_pow,fu,fv]
    have gv : v^p=U-V*c^p := by unfold v;rw [sub_pow_char,mul_pow,fu,fv]
    rw [mul_pow,mul_pow,pow_right_comm z,pow_right_comm (z⁻¹),inv_pow,gu,gv]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · have e : z^p=z := by unfold z;rw [div_pow,gu,gv,h]
      left;rw [h,e];exact ⟨rfl,rfl,rfl⟩
    · have e : z^p=z⁻¹ := by unfold z;rw [div_pow,gu,gv,h,mul_neg,←sub_eq_add_neg,sub_neg_eq_add,inv_div]
      right;rw [h,e,inv_inv,mul_neg,←sub_eq_add_neg,sub_neg_eq_add];exact ⟨rfl,rfl,rfl⟩)
    step pos eight le shape
  have w := (by decide : Nat.Coprime 3 2).mul_right cp
  rw [show 6*L=3*(2*L) by ring]
  exact dir.2.imp (fun h => (Nat.modEq_and_modEq_iff_modEq_mul w).mp ⟨dir.1,h⟩)
    (fun h => (Nat.modEq_and_modEq_iff_modEq_mul w).mp ⟨dir.1.trans con.symm,h⟩)

def gate {R : Type*} [CommRing R] (s k t a b : ℕ) (U : R) :=
  let r := D (-2*U^2-2) (2^(s+2)*(2*k+1)^t)
  Q (D r a) (-D r b) (2*k+1)

theorem localFactor (hp : p.Prime) (gt : 3<p) (dv : p ∣ n)
    (con : n ≡ 1 [MOD 3]) (shape : ∃ m, n+1=2^(s+3)*(2*k+1)^(t+1)*(2*m+1))
    (ab : b≤a) (od : Odd (a+b)) (U V : ZMod n) (norm : U^2-3*V^2= -2)
    (ok : ZMod.castHom dv (ZMod p) (gate s k t a b U)=0) :
    ∃ e : ℕ, 1<e ∧ e ∣ 2*k+1 ∧
      (p ≡ 1 [MOD 6*(2^(s+3)*e^(t+1))] ∨ p ≡ n [MOD 6*(2^(s+3)*e^(t+1))]) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) K).comp (ZMod.castHom dv (ZMod p))
  have two : (2:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=2),Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)
  have th : (3:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=3),Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) gt
  have nm := congrArg g norm
  simp only [map_sub,map_pow,map_mul,map_ofNat,map_neg] at nm
  obtain ⟨c,sq⟩ := IsAlgClosed.exists_pow_nat_eq (3:K) (by decide : 0<2)
  have tr := trace two sq nm
  have v : g (gate s k t a b U)=0 := by rw [RingHom.comp_apply,ok,map_zero]
  unfold gate at v
  simp only [mapQ,mapD,map_neg,map_sub,map_mul,map_ofNat,map_pow,←tr.2.2] at v
  obtain ⟨m,hm⟩ := shape
  have nz : ((2*k+1:ℕ):K)≠0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    intro z
    have w : p ∣ n+1 := by
      rw [hm];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_pow z (by omega : t+1≠0)) _) _
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub w dv)
  obtain ⟨e,he,de,j,oj,o⟩ := select tr.2.1 (by intro h;apply two;linear_combination -h) nz ab od v
  refine ⟨e,he,de,?_⟩
  have fu (x : ZMod n) : g x^p=g x := by simp [g,← map_pow,ZMod.pow_card]
  obtain ⟨w,hw⟩ := de
  have ow : Odd w := (show Odd (2*k+1) from ⟨k,rfl⟩).of_dvd_nat
    (by rw [hw];exact dvd_mul_left ..)
  have sh : ∃ r, n+1=2^(s+3)*e^(t+1)*(2*r+1) := by
    obtain ⟨r,hr⟩ := (ow.pow (n:=t+1)).mul (show Odd (2*m+1) from ⟨m,rfl⟩)
    exact ⟨r,by rw [hm,hw,mul_pow,←hr];ring⟩
  have cp : Nat.Coprime 3 (2^(s+3)*e^(t+1)) := by
    have cn : Nat.Coprime 3 (n+1) := by
      rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
      have : n%3=1 := con
      omega
    obtain ⟨r,h⟩ := sh
    exact cn.of_dvd_right ⟨_,h⟩
  have nn : 0<n := by have : n%3=1 := con;omega
  exact twist two th (fu U) (fu V) sq nm oj o (by positivity)
    (dvd_mul_of_dvd_left (show 2^3 ∣ 2^(s+3) from pow_dvd_pow _ (by omega)) _)
    (Nat.le_of_dvd nn dv) con cp sh
end LucasDeltaLift

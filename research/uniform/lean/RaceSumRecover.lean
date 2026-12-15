import RaceJointGate

/-! 只要求同一个素因子上的双侧阶。先还原两个正坐标，再作有界的和差检验。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}

structure Data (n F H R : ℕ) : Prop where
  two : 2≤n
  base : Aligned n F H
  plus : H ∣ n+1
  cop : F.Coprime H
  one : 1<R
  small : R<F*H
  left : F ∣ R-1
  right : H ∣ R+1
  skip : ¬ R ∣ n

def splitForm (n M R u v : ℕ) := n=(1+M*u)*(R+M*v)

theorem coords (d : Data n F H R) (bad : ¬ n.Prime) :
    ∃ u v, 0<u ∧ 0<v ∧ splitForm n (F*H) R u v := by
  obtain ⟨x,y,e,hx,hy,xf,xh,yf,yh⟩ := factors d.two d.base d.plus bad
  obtain ⟨u,hu⟩ := d.cop.mul_dvd_of_dvd_of_dvd xf xh
  have c : R ≡ y [MOD F*H] := by
    rw [←d.cop.lcm_eq_mul,Nat.modEq_and_modEq_iff_modEq_lcm.symm]
    refine ⟨((Nat.modEq_iff_dvd' d.one.le).mpr d.left).symm.trans
      ((Nat.modEq_iff_dvd' hy.le).mpr yf),?_⟩
    exact Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr d.right).trans
      (Nat.modEq_zero_iff_dvd.mpr yh).symm)
  have le : R≤y := ((Nat.mod_eq_of_lt d.small).symm.trans c).le.trans (Nat.mod_le _ _)
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' le).mp c
  have ne : R≠y := fun he => d.skip ⟨x,by rw [e,he,mul_comm]⟩
  refine ⟨u,v,?_,?_,?_⟩
  · by_contra! h;rw [show u=0 by omega,mul_zero] at hu;omega
  · by_contra! h;rw [show v=0 by omega,mul_zero] at hv;omega
  · unfold splitForm
    rw [e,show 1+F*H*u=x by omega,show R+F*H*v=y by omega]

theorem equations (d : Data n F H R) (e : splitForm n (F*H) R u v) :
    n/(F*H)=R*u+v+F*H*(u*v) ∧
    n/(F*H) ≡ u+v [MOD F] ∧ n/(F*H)+u ≡ v [MOD H] := by
  have h : n=R+F*H*(R*u+v+F*H*(u*v)) := by rw [e];ring
  have he : n/(F*H)=R*u+v+F*H*(u*v) := by
    conv_lhs => rw [h,Nat.add_mul_div_left _ _ (lt_of_le_of_lt (Nat.zero_le _) d.small),
      Nat.div_eq_of_lt d.small,zero_add]
  refine ⟨he,?_,?_⟩
  · have z : R ≡ 1 [MOD F] := ((Nat.modEq_iff_dvd' d.one.le).mpr d.left).symm
    have a := (z.mul_right u).add_right v
    rw [one_mul] at a
    rw [he]
    exact (by simpa only [add_zero] using a.add (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_right F H) (u*v))))
  · have z : R+1 ≡ 0 [MOD H] := Nat.modEq_zero_iff_dvd.mpr d.right
    rw [he,show R*u+v+F*H*(u*v)+u=(R+1)*u+F*H*(u*v)+v by ring]
    have a := (z.mul_right u).add (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_left H F) (u*v)))
    simpa using a.add_right v

theorem area (hu : 0<u) (hv : 0<v) (hr : 0<R)
    (e : splitForm n M R u v) : M^2*(u*v)<n ∧ u+v≤u*v+1 := by
  constructor
  · rw [e,show M^2*(u*v)=M*u*(M*v) by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  · nlinarith

def recover (s F : ℕ) := 2+(s+F-2)%F

theorem unique (d : Data n F H R) (small : n<(F+1)*(F*H)^2) (hu : 0<u) (hv : 0<v)
    (e : splitForm n (F*H) R u v) : recover (n/(F*H)) F=u+v := by
  have hf := d.base.1
  have hm := d.small
  obtain ⟨lt,le⟩ := area hu hv (by have := d.one;omega) e
  have h : u*v<F+1 := by
    by_contra! g
    exact lt.not_ge (small.le.trans (by rw [mul_comm];exact Nat.mul_le_mul_left _ g))
  have a := (equations d e).2.1.add_right (F-2)
  rw [show u+v+(F-2)=u+v-2+F by omega] at a
  unfold recover
  rw [Nat.add_sub_assoc hf _,show (n/(F*H)+(F-2))%F=(u+v-2+F)%F from a,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : u+v-2<F)]
  omega

theorem discriminant (e : splitForm n M R u v) :
    ∃ z : ℕ, (1+R+M*(u+v))^2=4*n+z^2 := by
  let x := 1+M*u
  let y := R+M*v
  rw [e,show 1+R+M*(u+v)=x+y by unfold x y;ring]
  change ∃ z : ℕ, (x+y)^2=4*(x*y)+z^2
  rcases le_total x y with h|h
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
    exact ⟨z,by rw [hz];ring⟩
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
    exact ⟨z,by rw [hz];ring⟩

theorem criterion (d : Data n F H R) (small : n<(F+1)*(F*H)^2)
    (no : ∀ z : ℕ, (1+R+F*H*recover (n/(F*H)) F)^2≠4*n+z^2) : n.Prime := by
  by_contra h
  obtain ⟨u,v,hu,hv,e⟩ := coords d h
  obtain ⟨z,hz⟩ := discriminant e
  exact no z (by rw [unique d small hu hv e,hz])

end BitRace.OrbitEnd.Joint.SumGate

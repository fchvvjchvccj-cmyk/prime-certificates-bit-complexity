import RaceSumSharp

/-! 将一个标量乘以形式三次单位根。在每个剩余域中可选择不同的共轭分支。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}
namespace Tower
variable {p j : ℕ} {K : Type} [Field K]

abbrev Quad (R : Type) [CommRing R] := QuadraticAlgebra R (-1) (-1)

def check {R : Type} [CommRing R] (z : R) (j : ℕ) : R :=
  QuadraticAlgebra.norm (cubic (pair (⟨0,z⟩ : Quad R) (7^j)).1)

variable {R : Type} [CommRing R]
def send (f : R →+* K) (w : K) (hw : w^2+w+1=0) : Quad R →+* K where
  toFun t := f t.re + w*f t.im
  map_zero' := by simp
  map_one' := by change f 1+w*f 0=1;simp
  map_add' := by intro t u;simp;ring
  map_mul' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    rw [QuadraticAlgebra.mk_mul_mk]
    simp only [map_add,map_mul,map_neg,map_one]
    linear_combination -f b*f d*hw

theorem push (f : R →+* K) (z : R) (w : K) (hw : w^2+w+1=0) (j : ℕ) :
    send f w hw (cubic (pair (⟨0,z⟩ : Quad R) (7^j)).1) =
      cubic (pair (w*f z) (7^j)).1 := by
  simp only [cubic,map_sub,map_add,map_pow,map_mul,map_one,map_ofNat,(pair_map (send f w hw) _ _).1]
  simp [send]

theorem resolve [IsAlgClosed K] (f : R →+* K) (z : R) (h : check z j=0) (two : (2:K)≠0) :
    ∃ w : K, w^2+w+1=0 ∧ cubic (pair (w*f z) (7^j)).1=0 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3:K) (by decide : 0<2)
  let w := (r-1)/2
  have hw : w^2+w+1=0 := by unfold w;field_simp;linear_combination hr
  have hv : (-1-w)^2+(-1-w)+1=0 := by linear_combination hw
  let t := cubic (pair (⟨0,z⟩ : Quad R) (7^j)).1
  have prod : send f w hw t * send f (-1-w) hv t = 0 := by
    change QuadraticAlgebra.norm t=0 at h
    have e := congrArg f h
    rw [QuadraticAlgebra.norm_def] at e
    simp only [map_zero,map_mul,map_one,map_neg,map_sub,map_add] at e
    change (f t.re+w*f t.im)*(f t.re+(-1-w)*f t.im)=0
    linear_combination e - (f t.im)^2*hw
  rcases mul_eq_zero.mp prod with e|e
  · exact ⟨w,hw,(push f z w hw j).symm.trans e⟩
  · exact ⟨_,hv,(push f z _ hv j).symm.trans e⟩

theorem primitive {x y : K} (prod : x*y=1) (hn : (7:K)≠0)
    (eq : cubic (pair (x+y) (7^j)).1=0) : orderOf x=7^(j+1) := by
  rw [pair_eq prod] at eq
  change cubic (x^(7^j)+y^(7^j))=0 at eq
  have hq : x^(7^j)*y^(7^j)=1 := by rw [←mul_pow,prod,one_pow]
  have top := traceSeven (x^(7^j)+y^(7^j))
  rw [eq,pair_eq hq,zero_pow (by decide : 2≠0),mul_zero,sub_eq_zero,←pow_mul,←pow_mul,←pow_succ] at top
  have pow : x^(7^(j+1))=1 := by
    have h : x^(7^(j+1))*y^(7^(j+1))=1 := by rw [←mul_pow,prod,one_pow]
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination x^(7^(j+1))*top - h
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one pow)
  apply Solo.force (r:=1) (s:=1) (by decide : Nat.Prime 7)
  · rw [one_mul,pow_one,←pow_succ]
    exact orderOf_dvd_of_pow_eq_one pow
  · rw [one_mul,orderOf_dvd_iff_pow_eq_one]
    intro he
    rw [he,one_mul] at hq
    rw [he,hq] at eq
    unfold cubic at eq
    apply hn
    linear_combination eq
end Tower
end BitRace.OrbitEnd.Joint.SumGate

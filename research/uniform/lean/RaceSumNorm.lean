import RaceSumRecover
import RaceJointTree

/-! 消去三次单位根。一条六次同余同时约束模三和模七。零分母只可能在十三出现。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}

section Algebra
variable {K : Type} [Field K]

def cubic {A : Type} [CommRing A] (a : A) := a^3+a^2-2*a-1

def norm {A : Type} [CommRing A] (z : A) :=
  let b := z^2+2*z
  let a := z^3+2*z-1
  a^2-a*b+b^2

theorem extract (z : K) (h : norm z=0) :
    ∃ x a : K, x^2+x+1=0 ∧ cubic a=0 ∧ z=x*a := by
  let A := z^3+2*z-1
  let B := z^2+2*z
  change A^2-A*B+B^2=0 at h
  have ex : ∃ x : K, x^2+x+1=0 ∧ A+B*x=0 := by
    by_cases hb : B=0
    · have ha : A=0 := by
        rw [hb] at h
        exact sq_eq_zero_iff.mp (by simpa using h)
      have hz : z≠0 := by
        intro he;unfold A at ha;simp [he] at ha
      have he : z+2=0 := (mul_eq_zero.mp (show z*(z+2)=0 by unfold B at hb;linear_combination hb)).resolve_left hz
      have aa := ha
      unfold A at ha
      rw [eq_neg_iff_add_eq_zero.mpr he] at ha
      refine ⟨3,?_,by rw [aa,hb];ring⟩
      linear_combination -ha
    · refine ⟨-A/B,?_,?_⟩
      · field_simp
        linear_combination h
      · field_simp;ring
  obtain ⟨x,hx,he⟩ := ex
  have cube : x^3=1 := by linear_combination (x-1)*hx
  refine ⟨x,x^2*z,hx,?_,by rw [←mul_assoc,←pow_succ',cube,one_mul]⟩
  unfold A B at he
  unfold cubic
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,show 2*3=3*2 by decide,pow_mul,cube,
    show 2*2=3+1 by decide,pow_succ x 3,cube]
  linear_combination he - 2*z*hx

theorem produce (x a : K) (hx : x^2+x+1=0) (ha : cubic a=0) :
    norm (x*a)=0 := by
  have h : (x*a)^3+2*(x*a)-1+((x*a)^2+2*(x*a))*x=0 := by
    unfold cubic at ha
    linear_combination ha + ((x-1)*(a^3+a^2)+2*a)*hx
  unfold norm
  dsimp
  linear_combination ((x*a)^3+2*(x*a)-1-((x*a)^2+2*(x*a))*(x+1))*h +
    ((x*a)^2+2*(x*a))^2*hx
end Algebra

theorem traceSeven {K : Type} [CommRing K] (a : K) :
    (pair a 7).1-2=(a-2)*cubic a^2 := by
  rw [show 7=2*3+1 by decide,Tree.odd,show 3=2*1+1 by decide,Tree.odd,
    show pair a 1=(a,a^2-2) by rw [show pair a 1=pair a (2*0+1) from rfl,Tree.odd];simp [pair];ring]
  unfold cubic
  ring

end BitRace.OrbitEnd.Joint.SumGate

import tools.e3.JointGate
namespace BitRace.Joint
open Signed
variable {K : Type} [Field K] {x y : K}

theorem oddHit (xy : x*y=1) {m : ℕ} (om : Odd m) :
    D (x+y) m=0 ↔ (-x^2)^m=1 := by
  rw [om.neg_pow,← pow_mul,pair xy]
  have e : x^m*y^m=1 := by rw [← mul_pow,xy,one_pow]
  rw [mul_comm 2 m,pow_mul,sq]
  constructor
  · intro h
    linear_combination -x^m*h+e
  intro h
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e)
  linear_combination -h+e

theorem turn (xy : x*y=1) : 2-(x+y)^2= -x^2 + -y^2 ∧ (-x^2)*(-y^2)=1 := by
  constructor
  · linear_combination -2*xy
  rw [neg_mul_neg,← mul_pow,xy,one_pow]

theorem collision (xy : x*y=1) {a b : ℕ} (le : b≤a) :
    D (x+y) a=D (x+y) b ↔ x^(a-b)=1 ∨ x^(a+b)=1 := by
  have za := pow_ne_zero a (left_ne_zero_of_mul_eq_one xy)
  have zb := pow_ne_zero b (left_ne_zero_of_mul_eq_one xy)
  have ha : x^a*y^a=1 := by rw [← mul_pow,xy,one_pow]
  have hb : x^b*y^b=1 := by rw [← mul_pow,xy,one_pow]
  have eq : (x^a-x^b)*(x^a*x^b-1) = x^a*x^b*((x^a+y^a)-(x^b+y^b)) := by
    linear_combination x^a*hb-x^b*ha
  rw [pair xy,pair xy,← sub_eq_zero,← mul_eq_zero_iff_left (mul_ne_zero za zb),← eq,
    mul_eq_zero,sub_eq_zero,sub_eq_zero,pow_add]
  apply or_congr_left
  conv_rhs => rw [← mul_left_inj' zb,← pow_add,Nat.sub_add_cancel le,one_mul]

theorem maximal {o B d a : ℕ} (hit : o ∣ B*d)
    (side : o ∣ B*a) (co : a.Coprime d) : o ∣ B := by
  have h := Nat.dvd_gcd hit side
  rwa [Nat.gcd_mul_left,co.symm.gcd_eq_one,mul_one] at h

theorem reverse (C P N X : ℚ) (defN : N=1+P*C) (ne : 1+P*X≠0) :
    (C-X)/(1+P*X)-C= -N*X/(1+P*X) ∧
    1+P*((C-X)/(1+P*X))=N/(1+P*X) ∧
    P^2*(X*(X-C)/(1+P*X))=(1+P*X)+N/(1+P*X)-N-1 := by
  subst N
  constructor
  · rw [div_sub' ne]; congr 1; ring
  constructor <;> field_simp <;> ring

theorem height (a b d F B k H u M t : ℚ)
    (p : 0<B) (f : 0≤F) (g : F≤B) (s : t≤F-1-F^2/B)
    (t0 : 0≤t) (t1 : t≤1) (d0 : 0≤d)
    (one : (F-1)*d+F*a+max (b-d) 0≤H-u*M)
    (two : B*(k-a)-d+F*a+max (b-d) 0≤H-u*M) :
    F*k+t*b≤H-u*M := by
  have l : t*(b-d)≤ max (b-d) 0 := by
    rcases le_total b d with c|c
    · exact le_trans (by nlinarith : t*(b-d)≤0) (le_max_right _ _)
    exact le_trans (by nlinarith : t*(b-d)≤b-d) (le_max_left _ _)
  have w := mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp (show F^2/B≤F-1-t by linarith)) d0
  apply le_of_mul_le_mul_left _ p
  linear_combination (B-F)*one+F*two+B*l+w

end BitRace.Joint

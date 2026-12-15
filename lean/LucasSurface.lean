import LucasPi
/-! 三条迹的曲面。先提升到代数闭域，再用无除法递推。 -/
namespace LucasSurface
variable {K : Type} [Field K] {x y z u v : K}
def tr (a : K) := a + a⁻¹
def mark (x y z : K) := x^2+y^2+z^2-x*y*z-4
def step (x y z : K) := (x^2-1)*y-x*z

theorem surface (hu : u ≠ 0) (hv : v ≠ 0) :
    mark (tr u) (tr v) (tr (u*v)) = 0 := by
  unfold mark tr; field_simp; ring

theorem fold (hu : u ≠ 0) (hv : v ≠ 0) :
    step (tr u) (tr v) (tr (u*v)) = tr (u^2/v) := by
  unfold step tr; field_simp; ring

theorem roots [IsAlgClosed K] (two : (2:K) ≠ 0) (x : K) :
    ∃ a : K, a ≠ 0 ∧ tr a = x := by
  obtain ⟨b,h⟩ := IsAlgClosed.exists_pow_nat_eq (x^2-4) (by decide : 0<2)
  have f : ((x+b)/2)*((x-b)/2)=1 := by field_simp; linear_combination -h
  exact ⟨_,left_ne_zero_of_mul_eq_one f,by rw [tr,inv_eq_of_mul_eq_one_right f];field_simp;ring⟩

theorem lift [IsAlgClosed K] (two : (2:K) ≠ 0) (h : mark x y z = 0) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ tr a = x ∧ tr b = y ∧ tr (a*b) = z := by
  obtain ⟨a,ha,rfl⟩ := roots two x
  obtain ⟨b,hb,rfl⟩ := roots two y
  have w : (z-tr (a*b))*(z-tr (a*b⁻¹))=0 := by
    rw [←h];unfold mark tr;field_simp;ring
  rcases mul_eq_zero.mp w with e|e
  · exact ⟨a,b,ha,hb,rfl,rfl,(sub_eq_zero.mp e).symm⟩
  · exact ⟨a,b⁻¹,ha,inv_ne_zero hb,rfl,by simp [tr,add_comm],(sub_eq_zero.mp e).symm⟩

theorem node {a b c d : K} (h : d*(a*b*c)=a^2+b^2+c^2-2*(a*b+a*c+b*c)) :
    mark (2+d*a) (2+d*b) (2+d*c) = 0 := by
  unfold mark; linear_combination -d^2*h

theorem project {a b c d : K} (h : d*(a*b*c)=a^2+b^2+c^2-2*(a*b+a*c+b*c)) :
    (a*b*c)*((2+d*a)^2-2-2) = d*(a*(a-b-c))^2 := by
  linear_combination d*a^2*h

theorem signCycle (two : (2:K) ≠ 0) (xx : x^2=1) (yy : y^2=1) (zz : z^2=1)
    (tot : x+y+z= -1) : (x= -1 ∨ y= -1 ∨ z= -1) ∧ ¬(x=y ∧ y=z) := by
  have s (a : K) (e : a^2=1) : a=1 ∨ a= -1 := sq_eq_one_iff.mp e
  rcases s x xx with rfl|rfl <;> rcases s y yy with rfl|rfl <;> rcases s z zz with rfl|rfl <;>
    simp_all only [and_self,or_true,true_or,not_true_eq_false] <;>
    first | grind | exfalso; apply two; linear_combination tot | exfalso; apply pow_ne_zero 2 two; linear_combination tot

theorem flipped (two : (2:K) ≠ 0) (a : K) (j : ℕ) (h : a^(2^j)= -1) :
    orderOf a = 2^(j+1) := by
  rw [pow_succ,←BitRace.Coupled.restore (by positivity)
    (fun _ hp g => hp.dvd_of_dvd_pow g),h]
  exact orderOf_eq_prime (by ring) (by intro e;apply two;linear_combination -e)

end LucasSurface

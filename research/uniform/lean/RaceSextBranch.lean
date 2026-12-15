import RaceSext

/-! 有符号合数分支。所有整除均保留实际阶的重数。 -/
namespace BitRace.Sext
variable {A N c i j E F : ℤ}

theorem zeroBranch (cop : IsCoprime E A) (cop' : IsCoprime F A) (dis : IsCoprime E F)
    (a : E ∣ 1+A*i-1) (b : F ∣ 1+A*i-1) : E*F ∣ i ∧ E*F ∣ i*j := by
  rw [add_sub_cancel_left] at a b
  have h := dis.mul_dvd (cop.dvd_of_dvd_mul_left a) (cop'.dvd_of_dvd_mul_left b)
  exact ⟨h,dvd_mul_of_dvd_left h _⟩

theorem fourBranch (cop : IsCoprime E A) (rel : N=(1+A*i)*(1+A*j))
    (a : E ∣ 1+A*j-1) (b : F ∣ 1+A*j+1) :
    E ∣ j ∧ E ∣ i*j ∧ F ∣ A*j+2 ∧ F ∣ 2*(N+1)-A^2*(i*j) := by
  rw [add_sub_cancel_left] at a
  have h := cop.dvd_of_dvd_mul_left a
  rw [show 1+A*j+1=A*j+2 by ring] at b
  refine ⟨h,dvd_mul_of_dvd_right h _,b,?_⟩
  rw [rel,show 2*((1+A*i)*(1+A*j)+1)-A^2*(i*j)=(A*i+2)*(A*j+2) by ring]
  exact dvd_mul_of_dvd_right b _

theorem liftOne (cop : IsCoprime E A) (rel : N=1+A*c)
    (a : E ∣ 1+A*i-N^2) : E ∣ c*(N+1)-i := by
  apply cop.dvd_of_dvd_mul_left
  rw [show A*(c*(N+1)-i)= -(1+A*i-N^2) by rw [rel]; ring]
  exact dvd_neg.mpr a

theorem doubleLift (rel : N=1+A*c) (pair : c=A*(i*j)+i+j)
    (cop : IsCoprime E A) (unit : IsCoprime (E^2) N)
    (a : E ∣ 1+A*i-N^2) (b : E ∣ 1+A*j-N^2) :
    E ∣ i-j ∧ E^2 ∣ (c-A*(i*j))^2-4*(i*j) ∧ E^2 ∣ N*(i*j)+(N+1)*c^2 := by
  have l := liftOne cop rel a
  have r := liftOne cop rel b
  have h : E ∣ i-j := by simpa only [sub_sub_sub_cancel_left] using dvd_sub r l
  refine ⟨h,?_,?_⟩
  · rw [pair,show (A*(i*j)+i+j-A*(i*j))^2-4*(i*j)=(i-j)^2 by ring]
    exact pow_dvd_pow_of_dvd h 2
  apply unit.dvd_of_dvd_mul_left
  rw [show N*(N*(i*j)+(N+1)*c^2)=(c*(N+1)-i)*(c*(N+1)-j) by rw [rel,pair]; ring,pow_two]
  exact mul_dvd_mul l r

theorem twoSix (unit : IsCoprime F N) (rel : N=(1+A*i)*(1+A*j))
    (a : F ∣ 1+A*i-N^2) (b : F ∣ N*(1+A*j)-1) (cyc : F ∣ N^3+1) :
    F ∣ N+1-A^2*(i*j) := by
  apply unit.dvd_of_dvd_mul_left
  rw [show N*(N+1-A^2*(i*j))=N*(1+A*i-N^2)+(N*(1+A*j)-1)+(N^3+1) by rw [rel]; ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right a _) b) cyc

theorem coincide {D : ℤ} (rel : N=1+A*c) (unit : IsCoprime E N)
    (odd : IsCoprime (E^2) (4*N)) (cyc : E ∣ N^2+N+1) (first : E ∣ N*D+(N+1)*c^2) :
    E^2 ∣ (c-A*D)^2-4*D ↔ E^2 ∣ N*D+(N+1)*c^2 := by
  have h : E ∣ c*(2*N+1)+A*D := by
    apply unit.dvd_of_dvd_mul_left
    rw [show N*(c*(2*N+1)+A*D)=c*(N^2+N+1)+A*(N*D+(N+1)*c^2) by rw [rel]; ring]
    exact dvd_add (dvd_mul_of_dvd_right cyc _) (dvd_mul_of_dvd_right first _)
  have a := pow_dvd_pow_of_dvd h 2
  rw [show (c-A*D)^2-4*D=(c*(2*N+1)+A*D)^2-4*N*(N*D+(N+1)*c^2) by rw [rel]; ring]
  exact ⟨fun z => odd.dvd_of_dvd_mul_left (by simpa using dvd_sub a z),
    fun z => dvd_sub a (dvd_mul_of_dvd_right z _)⟩

#print axioms zeroBranch
#print axioms fourBranch
#print axioms doubleLift
#print axioms twoSix
#print axioms coincide
end BitRace.Sext

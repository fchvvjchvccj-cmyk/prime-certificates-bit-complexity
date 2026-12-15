import RaceDuoGrid

/-! 将二进制迹的根公式从域推广到任意交换环。
    二次代数只用来证明恒等式，执行中仍然只用模 n 的迹。 -/

namespace BitRace.PlusTrace.Duo.Free
open Batch Finset
variable {R S : Type} [CommRing R] [CommRing S] {x y a : R} {e i j d : ℕ}


theorem square (h : x*y = 1) (j : ℕ) :
    (x^j+y^j)^2-2 = x^(2*j)+y^(2*j) := by
  have ht : x^j*y^j = 1 := by rw [← mul_pow,h,one_pow]
  rw [mul_comm 2 j,pow_mul,pow_mul]
  linear_combination 2*ht

theorem cross (h : x*y = 1) (j : ℕ) :
    (x^j+y^j)*(x^(j+1)+y^(j+1))-(x+y) = x^(2*j+1)+y^(2*j+1) := by
  have ht : x^j*y^j = 1 := by rw [← mul_pow,h,one_pow]
  rw [mul_comm 2 j,pow_succ,pow_succ y,pow_succ x (j*2),pow_succ y (j*2),pow_mul,pow_mul]
  linear_combination (x+y)*ht

theorem pair_eq (h : x*y = 1) (j : ℕ) :
    pair (x+y) j = (x^j+y^j,x^(j+1)+y^(j+1)) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [pair]
    split
    next hj => subst j; simp; norm_num
    next hj =>
      rw [ih (j/2) (by omega)]
      dsimp only
      rw [cross h]
      split
      next he =>
        rw [square h,show 2*(j/2) = j by omega]
      next he =>
        rw [square h,show 2*(j/2)+1 = j by omega,show 2*(j/2+1)=j+1 by omega]

/-- 二次扩张中的形式根，无需判别式可逆。 -/
theorem split (a : R) :
    ∃ x y : QuadraticAlgebra R (-1) a, x*y=1 ∧
      x+y=algebraMap R (QuadraticAlgebra R (-1) a) a := by
  let x : QuadraticAlgebra R (-1) a := QuadraticAlgebra.omega
  let f := algebraMap R (QuadraticAlgebra R (-1) a)
  refine ⟨x,f a-x,?_,by abel⟩
  apply QuadraticAlgebra.ext <;>
    simp [f,x,QuadraticAlgebra.omega] <;> rfl

theorem compose (a : R) (m n : ℕ) :
    (pair (pair a m).1 n).1 = (pair a (m*n)).1 := by
  obtain ⟨u,v,hu,he⟩ := split a
  let f := algebraMap R (QuadraticAlgebra R (-1) a)
  apply (QuadraticAlgebra.algebraMap_injective (a := (-1:R)) (b := a))
  have hm : u^m*v^m=1 := by rw [← mul_pow,hu,one_pow]
  rw [(pair_map f _ _).1,(pair_map f _ _).1,(pair_map f _ _).1,
    ← show u+v=f a from he,pair_eq hu,pair_eq hu]
  simp only [pair_eq hm,pow_mul]

theorem pair_two (m : ℕ) : (pair (2:R) m).1=2 := by
  rw [show (2:R)=1+1 by ring,pair_eq (one_mul (1:R))]
  simp

theorem lift_two {m : ℕ} (h : (pair a m).1=2) (j : ℕ) : (pair a (m*j)).1=2 := by
  rw [← compose,h,pair_two]

end BitRace.PlusTrace.Duo.Free

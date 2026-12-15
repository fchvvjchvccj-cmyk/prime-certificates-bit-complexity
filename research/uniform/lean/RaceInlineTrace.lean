import RaceJointRun

/-! 把 RacePlusTrace 的相邻迹恒等式推广到含零因子的交换环。
    形式二次扩张只用于证明，执行时仍用原来的二进制递推。 -/
namespace BitRace.OrbitEnd.Inline
open PlusTrace

variable {K : Type} [CommRing K] {x y : K}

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


theorem roots (a : K) :
    ∃ x y : QuadraticAlgebra K (-1) a, x*y=1 ∧ x+y=algebraMap K _ a := by
  refine ⟨⟨0,1⟩,⟨a,-1⟩,?_,?_⟩ <;> apply QuadraticAlgebra.ext <;> simp

theorem compose (a : K) (m j : ℕ) :
    (pair (pair a m).1 j).1 = (pair a (m*j)).1 := by
  obtain ⟨u,v,e,s⟩ := roots a
  let f := algebraMap K (QuadraticAlgebra K (-1) a)
  apply (show Function.Injective f from QuadraticAlgebra.algebraMap_injective)
  rw [(pair_map f _ _).1,(pair_map f _ _).1,(pair_map f _ _).1]
  change u+v=f a at s
  rw [←s,pair_eq e,pair_eq e]
  have h : u^m*v^m=1 := by rw [←mul_pow,e,one_pow]
  simp only [pair_eq h,pow_mul]

theorem recurrence (a : K) (j : ℕ) :
    (pair a (j+2)).1=a*(pair a (j+1)).1-(pair a j).1 := by
  obtain ⟨u,v,e,s⟩ := roots a
  let f := algebraMap K (QuadraticAlgebra K (-1) a)
  apply (show Function.Injective f from QuadraticAlgebra.algebraMap_injective)
  change u+v=f a at s
  rw [map_sub,map_mul,(pair_map f _ _).1,(pair_map f _ _).1,(pair_map f _ _).1,←s]
  simp only [pair_eq e,pow_succ]
  linear_combination -(u^j+v^j)*e

end BitRace.OrbitEnd.Inline

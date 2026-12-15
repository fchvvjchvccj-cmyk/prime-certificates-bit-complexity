import RaceInlineTrace

/-! 迹在二处的一阶项是指数的平方。直接给出整环外也有效的乘积等式，
    避免对可能是零因子的差值做除法。 -/
namespace BitRace.OrbitEnd.Inline
open PlusTrace

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

def slope (a : A) : ℕ → A
  | 0 => 0
  | 1 => 1
  | j+2 => a*slope a (j+1)-slope a j+2

theorem factor (a : A) (j : ℕ) : (pair a j).1-2=(a-2)*slope a j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [pair,slope]
  | one =>
    rw [Joint.Tree.odd a 0]
    simp [pair,slope]
    ring
  | more j h k =>
    rw [recurrence,slope]
    linear_combination a*k-h

theorem atTwo {a : A} (ha : f a=2) (j : ℕ) : f (slope a j)=(j:B)^2 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [slope]
  | one => simp [slope]
  | more j h k =>
    rw [slope,map_add,map_sub,map_mul,ha,h,k,map_ofNat]
    push_cast
    ring

theorem killPlus {a : A} {m u : ℕ} (top : (pair a (m*u)).1=2)
    (bad : f ((pair a m).1-2)=0) :
    ∃ z : A, ((pair a m).1-2)*z=0 ∧ f z=(u:B)^2 := by
  rw [map_sub,map_ofNat,sub_eq_zero] at bad
  exact ⟨slope (pair a m).1 u,by rw [←factor,compose,top,sub_self],atTwo f bad u⟩

theorem killMinus {a : A} {m u : ℕ} (top : a^(m*u)=1) (bad : f (a^m-1)=0) :
    ∃ z : A, (a^m-1)*z=0 ∧ f z=(u:B) := by
  rw [map_sub,map_one,sub_eq_zero] at bad
  refine ⟨∑ i ∈ Finset.range u, (a^m)^i,?_,?_⟩
  · rw [mul_comm,geom_sum_mul,←pow_mul,top,sub_self]
  · simp [map_sum,map_pow,show f a^m=1 by rwa [←map_pow]]

end BitRace.OrbitEnd.Inline

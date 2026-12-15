import LucasRayJump

/-! 对已验证的短返回，区分一般差分与真正的周期。两个接口都能反复接续。 -/
namespace LucasRayJump
open BitRace.Hidden LucasBlend
variable {R : Type} [CommRing R] {x : R} {m : ℕ}

theorem stable (h : D x m=2) (e : ℕ) : D (D x e) m=2 := by
  rw [compose,mul_comm,←compose,h]
  induction e using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more e a b => rw [D,a,b];ring

theorem part (h : D x m=2) (e : ℕ) :
    D x e=D x (e%m)+(e/m:R)*(D x (e%m+m)-D x (e%m)) := by
  have a := jump h (e/m) (e%m)
  rw [Nat.mul_comm (e/m) m,Nat.mod_add_div] at a
  exact a

def cycle (x : R) (m : ℕ) := D x m=2 ∧ D x (m+1)=x

theorem period (h : cycle x m) (e : ℕ) : D x (m+e)=D x e := by
  induction e using Nat.twoStepInduction with
  | zero => exact h.1
  | one => exact h.2
  | more e a b => rw [←Nat.add_assoc,D,Nat.add_assoc,b,a,D]

theorem reduce (h : cycle x m) (e : ℕ) : D x e=D x (e%m) := by
  have t := part h.1 e
  rw [Nat.add_comm (e%m) m,period h,sub_self,mul_zero,add_zero] at t
  exact t

theorem retained (h : cycle x m) (e : ℕ) : cycle (D x e) m := by
  refine ⟨stable h.1 e,?_⟩
  rw [compose,mul_add,mul_one,add_comm,jump h.1,Nat.add_comm e m,period h,sub_self,mul_zero,add_zero]

theorem follow (h : cycle x m) (e f : ℕ) :
    D (D x (e%m)) (f%m)=D x (e*f) := by
  rw [←reduce h e,←reduce (retained h e) f,compose]

end LucasRayJump

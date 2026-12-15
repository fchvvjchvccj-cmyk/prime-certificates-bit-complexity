import RaceSumBox

/-! 五个系数的容量乘积只损失区间宽比的三次方。定理允许任意大模数和区间。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}

namespace Quartic
variable {A B : ℕ}

theorem widths (ha : 0<A) (hb : A≤B)
    (gap : 5^5*n^3*B^3<M^10*A^3) :
    n^3<(M^2*A^2/5+1)*(M^2*A/5+1)*(M^2/5+1)*(M^2/(5*B)+1)*(M^2/(5*B^2)+1) := by
  have h : 0<B := by omega
  have h₀ := Nat.lt_mul_div_succ (M^2*A^2) (by decide : 0<5)
  have h₁ := Nat.lt_mul_div_succ (M^2*A) (by decide : 0<5)
  have h₂ := Nat.lt_mul_div_succ (M^2) (by decide : 0<5)
  have h₃ := Nat.lt_mul_div_succ (M^2) (by positivity : 0<5*B)
  have h₄ := Nat.lt_mul_div_succ (M^2) (by positivity : 0<5*B^2)
  have hh := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h₀ h₁) h₂) h₃) h₄
  apply Nat.lt_of_mul_lt_mul_left (a:=5^5*B^3)
  rw [show 5^5*B^3*n^3=5^5*n^3*B^3 by ring]
  apply lt_trans gap
  convert hh using 1 <;> ring

theorem budget (A B M : ℕ) :
    M^2*A^2/5+A*(M^2*A/5)+A^2*(M^2/5+B*(M^2/(5*B))+B^2*(M^2/(5*B^2)))≤A^2*M^2 := by
  have h₀ := Nat.mul_div_le (M^2*A^2) 5
  have h₁ := Nat.mul_le_mul_left A (Nat.mul_div_le (M^2*A) 5)
  have h₂ := Nat.mul_le_mul_left (A^2) (Nat.mul_div_le (M^2) 5)
  have h₃ := Nat.mul_le_mul_left (A^2) (Nat.mul_div_le (M^2) (5*B))
  have h₄ := Nat.mul_le_mul_left (A^2) (Nat.mul_div_le (M^2) (5*B^2))
  linarith only [h₀,h₁,h₂,h₃,h₄]

theorem existsShort (ha : 0<A) (hb : A≤B) (hn : 0<n)
    (gap : 5^5*n^3*B^3<M^10*A^3) :
    ∃ z : Vec, z≠0 ∧ fits z M n ∧ height z A B≤(A:ℤ)^2*M^2 := by
  exact short hn M A B (widths ha hb gap) (budget A B M)

theorem trap (ha : 0<A) (hb : A≤B) (hn : 0<n)
    (gap : 5^5*n^3*B^3<M^10*A^3) :
    ∃ z : Vec, z≠0 ∧ ∀ u : ℕ, A≤u → u≤B → 1+M*u ∣ n → val z u=0 := by
  have hm : 0<M := by by_contra! h;rw [show M=0 by omega] at gap;simp at gap
  obtain ⟨z,hz,f,e⟩ := existsShort ha hb hn gap
  refine ⟨z,hz,fun u l r hd => vanishes f ?_ (by exact_mod_cast hm) (by exact_mod_cast ha)
    (by exact_mod_cast l) (by exact_mod_cast r) e⟩
  exact_mod_cast hd
end Quartic
end BitRace.OrbitEnd.Joint.SumGate

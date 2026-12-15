import RaceTwistBox

/-! 固定几何宽比时得到 6/21 的指数。只断言短向量存在和捕获，不断言无根。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Twist.Six
variable {A B n M R : ℕ}

theorem widths (ha : 0<A) (hb : A≤B) (gap : 7^7*n^6*B^6<M^21*A^6) :
    n^6<(M^3*A^3/7+1)*(M^3*A^2/7+1)*(M^3*A/7+1)*(M^3/7+1)*
      (M^3/(7*B)+1)*(M^3/(7*B^2)+1)*(M^3/(7*B^3)+1) := by
  have h : 0<B := by omega
  have h₀ := Nat.lt_mul_div_succ (M^3*A^3) (by decide : 0<7)
  have h₁ := Nat.lt_mul_div_succ (M^3*A^2) (by decide : 0<7)
  have h₂ := Nat.lt_mul_div_succ (M^3*A) (by decide : 0<7)
  have h₃ := Nat.lt_mul_div_succ (M^3) (by decide : 0<7)
  have h₄ := Nat.lt_mul_div_succ (M^3) (by positivity : 0<7*B)
  have h₅ := Nat.lt_mul_div_succ (M^3) (by positivity : 0<7*B^2)
  have h₆ := Nat.lt_mul_div_succ (M^3) (by positivity : 0<7*B^3)
  have hh := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h₀ h₁) h₂) h₃) h₄) h₅) h₆
  apply Nat.lt_of_mul_lt_mul_left (a:=7^7*B^6)
  rw [show 7^7*B^6*n^6=7^7*n^6*B^6 by ring]
  apply lt_trans gap
  convert hh using 1 <;> ring

theorem budget (A B M : ℕ) :
    M^3*A^3/7+A*(M^3*A^2/7)+A^2*(M^3*A/7)+
    A^3*(M^3/7+B*(M^3/(7*B))+B^2*(M^3/(7*B^2))+B^3*(M^3/(7*B^3)))≤A^3*M^3 := by
  have h₀ := Nat.mul_div_le (M^3*A^3) 7
  have h₁ := Nat.mul_le_mul_left A (Nat.mul_div_le (M^3*A^2) 7)
  have h₂ := Nat.mul_le_mul_left (A^2) (Nat.mul_div_le (M^3*A) 7)
  have h₃ := Nat.mul_le_mul_left (A^3) (Nat.mul_div_le (M^3) 7)
  have h₄ := Nat.mul_le_mul_left (A^3) (Nat.mul_div_le (M^3) (7*B))
  have h₅ := Nat.mul_le_mul_left (A^3) (Nat.mul_div_le (M^3) (7*B^2))
  have h₆ := Nat.mul_le_mul_left (A^3) (Nat.mul_div_le (M^3) (7*B^3))
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆]

theorem trap (ha : 0<A) (hb : A≤B) (hn : 0<n) (hr : 0<R) (co : R.Coprime M)
    (gap : 7^7*n^6*B^6<M^21*A^6) :
    ∃ z : Vec, z≠0 ∧ fits z M R n ∧ height z A B≤(A:ℤ)^3*M^3 ∧
      ∀ u : ℕ, A≤u → u≤B → R+M*u ∣ n → val z u=0 := by
  have hm : 0<M := by by_contra! h;rw [show M=0 by omega] at gap;simp at gap
  obtain ⟨z,hz,f,e⟩ := short hn M R A B (widths ha hb gap) (budget A B M)
  refine ⟨z,hz,f,e,fun u l r hd => vanishes f ?_ (by exact_mod_cast hd)
    (by exact_mod_cast hr) (by exact_mod_cast hm) (by exact_mod_cast ha)
    (by exact_mod_cast l) (by exact_mod_cast r) e⟩
  exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using co)

end BitRace.OrbitEnd.Joint.SumGate.Twist.Six

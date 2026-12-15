import RaceDuoDigit

/-! 不限制第一位。四个系数无进位时，隐藏的商是显式八次式的正根。 -/
namespace BitRace.Duo
variable {j k v M : ℕ}

def a1 (j k v : ℕ) := 2*j+v+2*k
def a2 (j k v : ℕ) := j*v+2*k*(3*j+v)
def a3 (j k v : ℕ) := 4*k*j*(j+v)
def a4 (j k v : ℕ) := 2*k*j^2*v

theorem coeffs (jp : 1≤j) (kp : 1≤k) (vp : 1≤v) :
    2*a1 j k v≤5*a4 j k v ∧ 2*a2 j k v≤9*a4 j k v ∧
      a3 j k v≤4*a4 j k v := by
  have jl : j≤j^2 := by nlinarith
  have a : j^2≤k*j^2 := by nlinarith
  have b : k*j^2≤k*j^2*v := by nlinarith
  have c := Nat.mul_le_mul_left k jl
  have d := Nat.mul_le_mul_right v a
  have e := Nat.mul_le_mul_right v c
  have u : v≤j*v := by nlinarith
  have w : k≤k*j := by nlinarith
  have h := Nat.mul_le_mul_right v w
  have p := Nat.mul_le_mul_right v jl
  unfold a1 a2 a3 a4
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem expand (M j k v : ℕ) :
    (1+2*M*(1+M*j)*k)*((1+M*j)*(2+M*v)-1)=
      1+M*(a1 j k v+M*(a2 j k v+M*(a3 j k v+M*a4 j k v))) := by
  rw [show (1+M*j)*(2+M*v)-1=1+M*(2*j+v+M*j*v) by apply Nat.sub_eq_of_eq_add;ring]
  unfold a1 a2 a3 a4
  ring

theorem noCarry (jp : 1≤j) (kp : 1≤k) (vp : 1≤v) (mp : 1<M)
    (small : 5*((1+2*M*(1+M*j)*k)*((1+M*j)*(2+M*v)-1))<M^5) :
    a1 j k v<M ∧ a2 j k v<M ∧ a3 j k v<M ∧ a4 j k v<M := by
  have bound : 5*a4 j k v<M := by
    rw [expand] at small
    have h : 5*a4 j k v*M^4<M*M^4 := by
      simp only [mul_add] at small
      ring_nf at small ⊢
      omega
    exact Nat.lt_of_mul_lt_mul_right h
  obtain ⟨a,b,c⟩ := coeffs jp kp vp
  omega

def num (h b x : ℤ) := h*x-2*b
def den (x : ℤ) := 4*x^3
def relation (a c h b x : ℤ) :=
  (a*x-2*x^2-c)*(den x)^2+2*a*num h b x*den x-4*(num h b x)^2

theorem eliminate (j k v : ℕ) :
    num (a3 j k v) (a4 j k v) j=k*den j ∧
    relation (a1 j k v) (a2 j k v) (a3 j k v) (a4 j k v) j=0 := by
  unfold relation num den a1 a2 a3 a4
  push_cast
  constructor <;> ring

end BitRace.Duo

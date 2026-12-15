import LucasSpanFold

/-! 迹与伴随项共同演化。零位免乘固定的稠密参数，终点不除以判别式。 -/
namespace LucasSpan
open BitRace.Hidden LucasBlend
variable {A : Type} [CommRing A]

def V (x l : A) (i : ℕ) := 2*P x l (i+1)-x*P x l i

theorem evenJac (x l : A) (i : ℕ) :
    P x l (2*i)=P x l i*V x l i ∧
    V x l (2*i)=V x l i^2-2*l^i := by
  obtain ⟨e,f,_⟩ := twice x l i
  unfold V
  rw [e,f]
  exact ⟨rfl,by linear_combination -2*detP x l i⟩

theorem oddJac (x l : A) (i : ℕ) :
    2*P x l (i+1)=V x l i+x*P x l i ∧
    V x l (i+1)=x*P x l (i+1)-2*l*P x l i := by
  unfold V
  rw [show P x l (i+1+1)=x*P x l (i+1)-l*P x l i by rw [P]]
  constructor <;> ring

theorem exactJac {J B l : A} (a : J*B=l) (i : ℕ) :
    2*J^i=V (J+B) l i+(J-B)*P (J+B) l i := by
  unfold V
  rw [power a]
  ring

theorem scaleJac (x : A) (i : ℕ) : P x 1 i=F x i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [P,F]
  | one => simp [P,F]
  | more i a b => rw [P,F,a,b,one_mul]

theorem chain (x : A) (i j : ℕ) : F x (i*j)=F (D x i) j*F x i := by
  induction j using Nat.twoStepInduction with
  | zero => simp [F]
  | one => simp [F]
  | more j a b =>
    have t (k : ℕ) :
        F x (i+k+1)=F x (i+1)*F x (k+1)-F x i*F x k := add x i k
    have add' (k : ℕ) : F x (i+k)=F x i*F x (k+1)+(F x (i+1)-x*F x i)*F x k := by
      cases k with
      | zero => simp [F]
      | succ k => rw [←Nat.add_assoc,t,recur x k];ring
    rw [recur (D x i) j,sub_mul,mul_assoc,←a,←b,
      show i*(j+2)=i+(i+i*j) by ring,show i*(j+1)=i+i*j by ring,
      add' (i+i*j),t (i*j),add' (i*j),expr]
    linear_combination -F x (i*j)*cassini x i

end LucasSpan

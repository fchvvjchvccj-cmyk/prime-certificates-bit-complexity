import LucasWeave

/-! 任意范数的双迹检验。保留平方零余差，只有在约化以后才能直接消去。 -/
namespace LucasWeave
open LucasSpan
variable {A : Type} [CommRing A]

theorem sumV {a b l : A} (h : a*b=l) (i : ℕ) :
    V (a+b) l i=a^i+b^i := by
  have r : b*a=l := (mul_comm _ _).trans h
  rw [power h,power r,add_comm b a]
  unfold V
  ring

theorem mixV (x l : A) (i : ℕ) :
    V x l (2*i+1)=V x l i*V x l (i+1)-l^i*x := by
  obtain ⟨_,a,b⟩ := twice x l i
  unfold V
  rw [a,b,show P x l (i+1+1)=x*P x l (i+1)-l*P x l i by rw [P]]
  linear_combination -x*detP x l i

theorem mixP (x l : A) (i : ℕ) :
    P x l (2*i+1)=P x l (i+1)*V x l i-l^i ∧
    P x l (2*i+1)=P x l i*V x l (i+1)+l^i := by
  obtain ⟨_,a,_⟩ := twice x l i
  unfold V
  rw [a,show P x l (i+1+1)=x*P x l (i+1)-l*P x l i by rw [P]]
  constructor
  · linear_combination -detP x l i
  · linear_combination detP x l i

theorem squareError {a b l s t : A} (n : ℕ) (h : a*b=l) (m : s*t=l^n)
    (x : V (a+b) l n=s+t)
    (y : V (a+b) l (n+1)=a*s+b*t) : (a^n-s)^2=0 := by
  rw [sumV h] at x y
  rw [pow_succ,pow_succ] at y
  have e : (a-b)*(a^n-s)=0 := by linear_combination y-b*x
  have d : a^n-b^n=(a-b)*P (a+b) l n := by
    have r : b*a=l := (mul_comm _ _).trans h
    rw [power h,power r,add_comm b a]
    ring
  have p : (a^n-b^n)*(a^n-s)=0 := by
    rw [d,mul_right_comm,e,zero_mul]
  have f : s*t=a^n*b^n := by rw [m,←h,mul_pow]
  linear_combination p-s*x-f

theorem reduced [IsReduced A] {a b l s t : A} (n : ℕ) (h : a*b=l) (m : s*t=l^n)
    (x : V (a+b) l n=s+t)
    (y : V (a+b) l (n+1)=a*s+b*t) : a^n=s := by
  exact sub_eq_zero.mp (IsReduced.eq_zero _ ⟨2,squareError n h m x y⟩)

end LucasWeave

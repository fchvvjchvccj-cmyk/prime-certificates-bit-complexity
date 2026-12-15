import LucasDeltaWindow

/-! 在任意交换环验证六寄存器递推。用首一多项式消去，不在特化处除。 -/
namespace LucasDeltaBinary
open LucasDelta BitRace.Hidden Polynomial
variable {R : Type*} [CommRing R]

theorem steps (x : R) (j : ℕ) :
    D x (2*j)=(D x j)^2-2 ∧ D x (2*j+1)=D x j*D x (j+1)-x ∧
    D x j^2+D x (j+1)^2-x*D x j*D x (j+1)=4-x^2 := by
  induction j with
  | zero => norm_num [D];ring_nf;trivial
  | succ j ih =>
    have even : D x (2*(j+1))=D x (j+1)^2-2 := by
      rw [show 2*(j+1)=2*j+2 by omega,D,ih.1,ih.2.1]
      linear_combination -ih.2.2
    refine ⟨even,?_,?_⟩
    · rw [show 2*(j+1)+1=2*j+1+2 by omega,D,show 2*j+1+1=2*(j+1) by omega,
        even,ih.2.1,show D x (j+1+1)=x*D x (j+1)-D x j by rw [D]]
      ring
    rw [show D x (j+1+1)=x*D x (j+1)-D x j by rw [D]]
    linear_combination ih.2.2

theorem binary (x y : R) (j : ℕ) :
    Q x y (2*j)=(D x j+D y j)*Q x y j ∧
    Q x y (2*j+1)=D x j*Q x y (j+1)+D y (j+1)*Q x y j-1 := by
  have general (u v : Polynomial R) (h : (u-v).Monic) :
      Q u v (2*j)=(D u j+D v j)*Q u v j ∧
      Q u v (2*j+1)=D u j*Q u v (j+1)+D v (j+1)*Q u v j-1 := by
    constructor
    · rw [←mul_cancel_left_mem_nonZeroDivisors h.mem_nonZeroDivisors,diff,
        (steps u j).1,(steps v j).1,mul_left_comm (u-v),diff];ring
    rw [←mul_cancel_left_mem_nonZeroDivisors h.mem_nonZeroDivisors,diff,
      (steps u j).2.1,(steps v j).2.1]
    linear_combination -D u j*diff u v (j+1)-D v (j+1)*diff u v j
  obtain ⟨a,b⟩ := general X (C y) (monic_X_sub_C y)
  have f := congrArg (evalRingHom x) a
  have g := congrArg (evalRingHom x) b
  simp only [map_add,map_sub,map_mul,map_one,mapQ,mapD,
    show evalRingHom x X=x from eval_X,show evalRingHom x (C y)=y from eval_C] at f g
  exact ⟨f,g⟩
end LucasDeltaBinary

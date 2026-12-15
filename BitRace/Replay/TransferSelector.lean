import BitRace.ResolventRace

/-! The quotient (Q(T)-Q(c))/(T-c) vanishes on all other
orbit values and evaluates to Q'(c) on the selected value. -/
namespace BitRace.PowerClass.Scalar.Transfer
open Polynomial Finset
open scoped Classical
variable {n h t c : ℕ} {Q : ℤ[X]} {K : Type} [Field K] {z : K}

noncomputable def divided (Q : ℤ[X]) (c : ℕ) := Q /ₘ (X-C (c:ℤ))

theorem division (Q : ℤ[X]) (c : ℕ) :
    (X-C (c:ℤ))*divided Q c = Q-C (Q.eval (c:ℤ)) := by
  have e := modByMonic_add_div Q (X-C (c:ℤ))
  rw [modByMonic_X_sub_C_eq_C_eval] at e
  exact eq_sub_of_add_eq' e

theorem at_self (Q : ℤ[X]) (c : ℕ) :
    (divided Q c).eval (c:ℤ) = Q.derivative.eval (c:ℤ) := by
  have e := congrArg derivative (division Q c)
  rw [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
    derivative_sub,derivative_C,sub_zero,one_mul] at e
  conv_rhs => rw [← e,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]

theorem cast (f : ℤ[X]) (c : ℕ) :
    (LocalNorm.reduce K f).eval (c:K) = ((f.eval (c:ℤ):ℤ):K) := by
  have e : (c:K) = (Int.castRingHom K) (c:ℤ) := by simp
  rw [LocalNorm.reduce,e,eval_map,eval₂_at_apply]
  rfl

theorem selected (x : K) (root : (LocalNorm.reduce K Q).eval x = 0)
    (other : ((Q.eval (c:ℤ):ℤ):K) = 0) :
    (LocalNorm.reduce K (divided Q c)).eval x =
      if x = (c:K) then ((Q.derivative.eval (c:ℤ):ℤ):K) else 0 := by
  split
  next eq => rw [eq,cast,at_self]
  next different =>
    have e := congrArg (fun p : ℤ[X] => (LocalNorm.reduce K p).eval x) (division Q c)
    unfold LocalNorm.reduce at root ⊢
    simp only [LocalNorm.reduce,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,
      eval_mul,eval_sub,eval_X,eval_C,Int.coe_castRingHom,root,other,sub_zero,
      Int.cast_natCast] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr different)

theorem all (q : Resolvent n h t Q) (high : 0 < h) (root : IsPrimitiveRoot z h) :
    (LocalNorm.reduce K Q).eval ((LocalNorm.reduce K (probe n h t)).eval z) = 0 := by
  have hprod := LocalNorm.spread (probe n h t) root
  rw [← q.2.2,LocalNorm.reduce,Polynomial.map_pow] at hprod
  let x := (LocalNorm.reduce K (probe n h t)).eval z
  have e : ((LocalNorm.reduce K Q).eval x) ^ period n h = 0 := by
    rw [← eval_pow,LocalNorm.reduce,hprod,eval_prod]
    apply prod_eq_zero (mem_primitiveRoots high |>.mpr root)
    rw [eval_sub,eval_X,eval_C,sub_self]
  exact of_not_not (fun ne => (pow_ne_zero _ ne) e)

end BitRace.PowerClass.Scalar.Transfer

import RaceJacSum

/-! 以三为特征的循环群代数中符号元的逆。 -/
namespace BitRace.Jac
open Finset

theorem total (k : ℕ) :
    ∑ i ∈ range (3^k), sign (3*3^k) (1+3*i) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    let m := 3^k
    have e : 3^(k+1)=m+m+m := by unfold m; rw [pow_succ]; omega
    rw [e,sum_range_add,sum_range_add,←sum_add_distrib,←sum_add_distrib,←ih]
    apply sum_congr rfl
    intro i hi
    have small : 1+3*i<3*m := by
      have h := mem_range.mp hi
      omega
    have t := (liftSigns small).2.2
    change _ = sign (3*m) (1+3*i)
    rw [show 3*(m+m+m)=3*(3*m) by omega,
      show 1+3*(m+i)=1+3*i+3*m by omega,
      show 1+3*(m+m+i)=1+3*i+2*(3*m) by omega,t]

theorem theta {S : Type*} [CommRing S] [CharP S 3] (x : S) (k : ℕ)
    (per : x^(3^k)=1) (e : ℕ → ℕ) :
    (∑ i ∈ range (3^k), (sign (3*3^k) (1+3*i) : S)*x^(e i))^(3^k)=1 := by
  have h := congrArg (fun a : ℤ => (a : S)) (total k)
  simp only [Int.cast_sum,Int.cast_one] at h
  rw [sum_pow_char_pow,←h]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,←pow_mul,mul_comm (e i),pow_mul,per,one_pow,mul_one]
  unfold sign
  split <;> simp [Odd.neg_one_pow (show Odd (3^k) from Odd.pow (by decide))]

#print axioms total
#print axioms theta
end BitRace.Jac

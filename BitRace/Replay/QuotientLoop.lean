import BitRace.Replay.QuotientSpin

/-! A full sweep of d coefficient permutations advances the cyclic
power by one. Exactly phi(h) permutations cover all m Newton rows. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
variable {n h t i j : ℕ} {f : ℤ[X]} {Q : ℤ[X]}

noncomputable def sweep (n h t : ℕ) (f : ℤ[X]) : ℕ → ℤ[X]
  | 0 => f
  | k+1 => push h (n^k%h) t (sweep n h t f k)

theorem sweep_size (deg : f.natDegree < h) (n t i : ℕ) :
    (sweep n h t f i).natDegree < h := by
  induction i with
  | zero => exact deg
  | succ i ih => exact push_short ih _ _

theorem running (deg : f.natDegree < h) (n t i : ℕ) :
    sweep n h t f i = (f*∏ k ∈ range i, (C (t:ℤ)-X^(n^k%h)))%ₘ(X^h-C 1) := by
  have m := monic_X_pow_sub_C (1:ℤ) (show h ≠ 0 by omega)
  induction i with
  | zero =>
    rw [sweep,range_zero,prod_empty,mul_one,eq_comm,modByMonic_eq_self_iff m]
    exact degree_lt_degree (deg.trans_eq (natDegree_X_pow_sub_C _).symm)
  | succ i ih =>
    rw [sweep,push_eq (sweep_size deg _ _ _),ih,prod_range_succ,← mul_assoc]
    symm
    apply modByMonic_eq_of_dvd_sub m
    rw [← sub_mul,modByMonic_eq_sub_mul_div,sub_sub_cancel]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem next_row (n t j : ℕ) (pos : 0 < h) :
    sweep n h t (folded n h t j) (period n h) = folded n h t (j+1) :=
  (running (narrow pos _ _ _) n t _).trans (update n h t j pos).symm

theorem counts (ok : Resolvent n h t Q) :
    Q.natDegree*period n h = h.totient ∧
    Q.natDegree*period n h*h ≤ h^2 := by
  refine ⟨ok.2.1,?_⟩
  rw [ok.2.1,pow_two]
  exact Nat.mul_le_mul_right h (Nat.totient_le h)

theorem push_value (f : ℤ[X]) (hi : i < h) (hj : j < h) (t n : ℕ) :
    ((push h j t f).coeff i : ZMod n) =
      (t:ZMod n)*(f.coeff i:ZMod n)-(f.coeff (slot h j i):ZMod n) := by
  rw [push,coeff_sub,coeff_C_mul,get hi hj,Int.cast_sub,Int.cast_mul,Int.cast_natCast]

end BitRace.PowerClass.Scalar

import BitRace.Replay.QuotientTable

/-! Computing a cyclic power uses a sequence of small shifts and
multiplications by the common evaluation point. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
variable {h j i n t : ℕ} {f : ℤ[X]}

noncomputable def spin (h j : ℕ) (f : ℤ[X]) :=
  ∑ i ∈ range h, C (f.coeff i) * X^((i+j)%h)

def slot (h j i : ℕ) := if j ≤ i then i-j else h+i-j

theorem before (hi : i < h) (hj : j < h) :
    slot h j i < h ∧ (slot h j i+j)%h=i := by
  rw [slot]
  split
  next le => exact ⟨by omega,by rw [Nat.sub_add_cancel le,Nat.mod_eq_of_lt hi]⟩
  next no =>
    refine ⟨by omega,?_⟩
    rw [Nat.sub_add_cancel (by omega),Nat.add_mod_left,Nat.mod_eq_of_lt hi]

theorem get (hi : i < h) (hj : j < h) (f : ℤ[X]) :
    (spin h j f).coeff i = f.coeff (slot h j i) := by
  obtain ⟨small,hit⟩ := before hi hj
  rw [spin,finsetSum_coeff,sum_eq_single (slot h j i)]
  · rw [coeff_C_mul_X_pow,ite_eq_left hit.symm]
  · intro k hk ne
    rw [coeff_C_mul_X_pow,ite_eq_right]
    intro e
    have same : k+j ≡ slot h j i+j [MOD h] := e.symm.trans hit.symm
    exact ne ((Nat.ModEq.add_right_cancel' _ same).eq_of_lt_of_lt (mem_range.mp hk) small)
  · exact fun no => (no (mem_range.mpr small)).elim

theorem spin_small (pos : 0 < h) (j : ℕ) (f : ℤ[X]) : (spin h j f).natDegree < h := by
  refine lt_of_le_of_lt ?_ (show h-1 < h by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Nat.mod_lt (i+j) pos;omega)

theorem cycle_eq (h i : ℕ) :
    X^h-C (1:ℤ) ∣ X^i-X^(i%h) := by
  have e : X^i - X^(i%h) = ((∑ a ∈ range (i/h), ((X:ℤ[X])^h)^a)*(X^h-1))*X^(i%h) := by
    rw [geom_sum_mul,sub_mul,one_mul,← pow_mul,← pow_add,add_comm (h*(i/h)),Nat.mod_add_div]
  rw [map_one,e]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem spin_eq (deg : f.natDegree < h) (j : ℕ) :
    X^h-C (1:ℤ) ∣ f*X^j-spin h j f := by
  conv_rhs => lhs;lhs;rw [f.as_sum_range_C_mul_X_pow' deg]
  rw [Finset.sum_mul,spin,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [mul_assoc,← pow_add,← mul_sub]
  exact dvd_mul_of_dvd_right (cycle_eq _ _) _

noncomputable def push (h j t : ℕ) (f : ℤ[X]) :=
  C (t:ℤ)*f - spin h j f

theorem push_short (deg : f.natDegree < h) (j t : ℕ) :
    (push h j t f).natDegree < h :=
  (natDegree_sub_le _ _).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt deg)
    (spin_small (by omega) _ _))

theorem push_eq (deg : f.natDegree < h) (j t : ℕ) :
    push h j t f = (f*(C (t:ℤ)-X^j))%ₘ(X^h-C 1) := by
  have mon := monic_X_pow_sub_C (1:ℤ) (show h ≠ 0 by omega)
  have ok : (push h j t f).degree < (X^h-C (1:ℤ)).degree :=
    degree_lt_degree ((push_short deg j t).trans_eq (natDegree_X_pow_sub_C _).symm)
  refine ((modByMonic_eq_self_iff mon).mpr ok).symm.trans
    (modByMonic_eq_of_dvd_sub mon ?_)
  rw [push,mul_sub,mul_comm f (C _),sub_sub_sub_cancel_left]
  exact spin_eq deg j

end BitRace.PowerClass.Scalar

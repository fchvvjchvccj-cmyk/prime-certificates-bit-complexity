import BitRace.Replay.PeriodBase

/-! Replace polynomial composition by a permutation of exponent
slots of length h. No exponent outside [0,h) is emitted. -/
namespace BitRace.PowerClass
open Polynomial Finset
variable {n h : ℕ} {P : (ZMod n)[X]}

noncomputable def rotate (n h : ℕ) (P : (ZMod n)[X]) :=
  ∑ i ∈ range (P.natDegree+1), C (P.coeff i) * X^((n%h)*i%h)

theorem small (pos : 1 < h) (P : (ZMod n)[X]) :
    (rotate n h P).natDegree < h := by
  refine lt_of_le_of_lt ?_ (show h-1 < h by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by
    have := Nat.mod_lt (n%h*i) (show 0 < h by omega)
    omega)

theorem no_overlap (cop : n.Coprime h) {i j : ℕ} (a : i < h) (b : j < h)
    (eq : (n%h)*i%h = (n%h)*j%h) : i=j := by
  have e : n*i ≡ n*j [MOD h] :=
    (((Nat.mod_modEq n h).mul_right i).symm.trans
      (show (n%h)*i ≡ (n%h)*j [MOD h] from eq)).trans ((Nat.mod_modEq n h).mul_right j)
  exact (Nat.ModEq.cancel_left_of_coprime cop.symm.gcd_eq_one e).eq_of_lt_of_lt a b

theorem cycle (div : P ∣ cyclotomic h (ZMod n)) (k : ℕ) :
    P ∣ X^k-X^(k%h) := by
  have h1 : P ∣ X^h-1 := div.trans (cyclotomic.dvd_X_pow_sub_one _ _)
  have e : X^k - X^(k%h) = ((∑ i ∈ range (k/h), ((X: (ZMod n)[X])^h)^i)*(X^h-1))*X^(k%h) := by
    rw [geom_sum_mul,sub_mul,one_mul,← pow_mul,← pow_add,add_comm (h*(k/h)),Nat.mod_add_div]
  rw [e]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _

theorem equivalent (div : P ∣ cyclotomic h (ZMod n)) :
    P ∣ P.comp (X^(n%h)) ↔ P ∣ rotate n h P := by
  have e : P.comp (X^(n%h)) = ∑ i ∈ range (P.natDegree+1), C (P.coeff i)*X^(n%h*i) := by
    conv_lhs => lhs;rw [P.as_sum_range_C_mul_X_pow]
    simp only [Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,pow_mul]
  have d : P ∣ P.comp (X^(n%h))-rotate n h P := by
    rw [e,rotate,← sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (cycle div _) _
  exact ⟨fun hit => (dvd_sub_right hit).mp d,fun hit =>
    (dvd_sub_left hit).mp d⟩

end BitRace.PowerClass

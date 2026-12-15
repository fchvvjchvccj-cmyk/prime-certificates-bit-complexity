import RaceSextRows

/-! 分裂点的二项式系数与三个提升方向。 -/
namespace BitRace.Jac
open Finset
variable {p u : ℕ} [Fact p.Prime]

def reading (p u : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ x : (ZMod p)ˣ, (x : ZMod p)^u*(1-(x : ZMod p))^u

theorem expand (p u : ℕ) [Fact p.Prime] :
    reading p u = ∑ j ∈ range (u+1), (if p-1 ∣ u+j then (-1 : ZMod p) else 0) *
        ((-1 : ZMod p)^j * u.choose j) := by
  unfold reading
  have term (x : ZMod p) : x^u*(1-x)^u =
      ∑ j ∈ range (u+1), x^(u+j)*((-1 : ZMod p)^j * u.choose j) := by
    rw [show 1-x=(-1)*x+1 by ring,add_pow,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_pow,pow_add,one_pow]
    ring
  simp_rw [term]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←sum_mul,FiniteField.sum_pow_units,ZMod.card]

theorem direction (pos : 0<u) (short : u<p-1) :
    reading p u=0 ↔ 2*u<p-1 := by
  rw [expand]
  have only (j : ℕ) (hj : j ∈ range (u+1)) (dvd : p-1 ∣ u+j) : u+j=p-1 := by
    rw [mem_range] at hj
    obtain ⟨a,ha⟩ := dvd
    rcases a with _|_|a
    · simp at ha; omega
    · simpa using ha
    · have h : 2*(p-1) ≤ (p-1)*(a+1+1) := by
        rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
      omega
  constructor
  · intro vanish
    by_contra bad
    let j := p-1-u
    have eq : u+j=p-1 := by unfold j; omega
    have hj : j ∈ range (u+1) := mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem j hj (by
      intro b hb ne
      rw [ite_eq_right (show ¬p-1 ∣ u+b from fun h => ne (by have := only b hb h; omega)),zero_mul]),
      ite_eq_left (show p-1 ∣ u+j by rw [eq])] at vanish
    have nz : (↑(u.choose j) : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      intro d
      have hp : p.Prime := Fact.out
      have lt := hp.dvd_factorial.mp (show p ∣ u.factorial by
        rw [←Nat.choose_mul_factorial_mul_factorial (show j≤u by omega)]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _)
      omega
    exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero)
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) nz) vanish
  intro h
  apply sum_eq_zero
  intro b hb
  have bnd := mem_range.mp hb
  rw [ite_eq_right (show ¬ p-1 ∣ u+b from fun d => by have := only b hb d; omega),zero_mul]

def sign (c x : ℕ) : ℤ := if 2*x<c then 1 else -1

theorem liftSigns {c x : ℕ} (small : x<c) :
    sign (3*c) x = 1 ∧ sign (3*c) (x+2*c) = -1 ∧
    sign (3*c) x + sign (3*c) (x+c) + sign (3*c) (x+2*c) = sign c x := by
  unfold sign
  split_ifs <;> omega

#print axioms direction
#print axioms liftSigns
end BitRace.Jac

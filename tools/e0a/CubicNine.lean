import CubicWide

/-! 参数为零时，同一几何根给出模九的带符号方向。 -/
namespace BitRace.CubicGate.Actual.Parts
variable {K : Type*} [Field K] {u : K}

def trace9 (u : K) : K := -(u+u⁻¹)

theorem traceStep (hu : u ≠ 0) : 2-trace9 u^2=trace9 (u^2) := by
  unfold trace9
  field_simp
  ring

theorem traceRoot (ord : orderOf u=9) : poly 0 (trace9 u)=0 := by
  have t := pow_orderOf_eq_one u
  rw [ord] at t
  have hu : u ≠ 0 := by intro z; simp [z] at t
  have ne : u^3-1 ≠ 0 := by
    intro eq
    have l := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp eq)
    rw [ord] at l
    contradiction
  have e : u^6+u^3+1=0 := by
    apply mul_left_cancel₀ ne
    linear_combination t
  simp only [poly,trace9,Nat.cast_zero,zero_mul,sub_zero,zero_add]
  field_simp
  linear_combination -e

theorem traceDirection {p j : ℕ} [Fact p.Prime] [CharP K p]
    (ord : orderOf u=9) (dir : (trace9 u)^p=trace9 (u^(2^j))) :
    p ≡ 2^j [MOD 9] ∨ 9 ∣ p+2^j := by
  have t := pow_orderOf_eq_one u
  rw [ord] at t
  have hu : u ≠ 0 := by intro z; simp [z] at t
  have e : trace9 (u^p)=trace9 (u^(2^j)) := by
    rw [← dir]
    change trace9 (frobenius K p u) = frobenius K p (trace9 u)
    simp only [trace9,map_neg,map_add,map_inv₀]
  have alt (a b : K) (ha : a≠0) (hb : b≠0) (h : trace9 a=trace9 b) :
      a=b ∨ a*b=1 := by
    unfold trace9 at h
    field_simp at h
    suffices (a-b)*(a*b-1)=0 by simpa only [mul_eq_zero,sub_eq_zero] using this
    linear_combination -h
  rcases alt _ _ (pow_ne_zero _ hu) (pow_ne_zero _ hu) e with l|l
  · left
    rw [← ord]
    exact eqExp t (by decide) l
  right
  rw [← ord,orderOf_dvd_iff_pow_eq_one,pow_add]
  exact l

end BitRace.CubicGate.Actual.Parts

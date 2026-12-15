import Conjectures.PrimeCertificates.UniformPairResearch.ReducedAlgorithm

namespace UniformPair.Reduced

open Finset

theorem smaller {b : ℕ} (hb : 0 < b) : radius b < limit b := by
  rw [quartic]
  unfold limit spanBound side
  ring_nf
  omega

theorem radius_le (b : ℕ) : radius b ≤ 64*(b+1)^4 := by
  rw [quartic]
  ring_nf
  omega

theorem shifts_le {b r : ℕ} (hr : r ≤ radius b) :
    shifts b r ≤ 16*(b+1)^3 := by
  have sq : r.sqrt ≤ 8*(b+1)^2 := by
    apply Nat.sqrt_le_sqrt at hr
    have e : radius b ≤ (8*(b+1)^2)^2 := by
      convert radius_le b using 1
      ring
    rw [sq] at e
    exact hr.trans ((Nat.sqrt_le_sqrt e).trans_eq (Nat.sqrt_eq _))
  apply (min_le_right _ _).trans
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left (2*b) sq) 1).trans
  ring_nf
  omega

/-- 按底数求和，不假设过滤后不同的底数给出不同的模数。 -/
def bases (b : ℕ) := (Icc 2 (radius b)).filter fun l =>
  l.Prime ∧ side b * side b ≤ peak (radius b) l

/-- 所有循环均无提前退出时检查的平移量总数。 -/
def checks (b : ℕ) := ∑ l ∈ bases b, shifts b (peak (radius b) l)

theorem checks_le (b : ℕ) : checks b ≤ 1024*(b+1)^7 := by
  have card : (bases b).card ≤ radius b := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ ∑ _ ∈ bases b, 16*(b+1)^3 := by
      apply sum_le_sum
      intro l hl
      obtain ⟨mem,hl,_⟩ := mem_filter.mp hl
      exact shifts_le (peak_spec hl (mem_Icc.mp mem).2).2.1
    _ = (bases b).card * (16*(b+1)^3) := by rw [sum_const, smul_eq_mul]
    _ ≤ 64*(b+1)^4 * (16*(b+1)^3) :=
      Nat.mul_le_mul_right _ (card.trans (radius_le b))
    _ = _ := by ring

end UniformPair.Reduced

import BitRace.GramRace

/-! A short congruence from the same Euclidean basis as the earlier
full-modulus probe, now stopped at the two-thirds threshold. -/
namespace BitRace.Offset
open AffineBox.Cut

variable {n u v A B H : ℕ} {g : ZMod n}

def Drift (g : ZMod n) (H : ℕ) :=
  ∃ d : ℕ, 0 < d ∧ d ≤ H ∧ ∃ r : ℤ, -(H:ℤ)^2 ≤ r ∧ r ≤ (H:ℤ)^2 ∧
    g*d+(r : ZMod n) = 0

theorem flip (h : Drift (-g) H) : Drift g H := by
  obtain ⟨d,p,l,r,lo,hi,eq⟩ := h
  refine ⟨d,p,l,-r,by omega,by omega,?_⟩
  rw [Int.cast_neg]
  rw [neg_mul] at eq
  linear_combination -eq

theorem find (h : Basis g u v A B) (low : H^2 ≤ u) (size : n < H^3) :
    Drift g H := by
  induction v using Nat.strong_induction_on generalizing u A B g with
  | ind v ih =>
    by_cases small : v < H^2
    · have lim : B ≤ H := by
        have hb : H^2*B ≤ n := (Nat.mul_le_mul_right _ low).trans
          ((Nat.le_add_right _ _).trans_eq h.det)
        rw [pow_succ] at size
        exact le_of_not_gt fun bad => size.not_ge ((Nat.mul_le_mul_left _ bad.le).trans hb)
      have z : (v:ℤ) < (H:ℤ)^2 := by exact_mod_cast small
      exact ⟨B,h.pos,lim,v,by have : 0 ≤ (H:ℤ)^2 := sq_nonneg _;omega,z.le,
        by rw [Int.cast_natCast,h.right,neg_add_cancel]⟩
    have hv : 0 < v := by
      have : 0 < H := by by_contra! no;rw [Nat.eq_zero_of_le_zero no] at size;simp at size
      exact lt_of_lt_of_le (by positivity) (le_of_not_gt small)
    exact flip (ih (u%v) (Nat.mod_lt _ hv) (advance h hv) (le_of_not_gt small))

theorem drift (g : ZMod n) (small : H^2 ≤ n) (size : n < H^3) : Drift g H := by
  have hn : 0 < n := by
    have : 0 < H := by by_contra! no;rw [Nat.eq_zero_of_le_zero no] at size;simp at size
    exact lt_of_lt_of_le (by positivity) small
  exact flip (find (initial hn g) small size)

end BitRace.Offset

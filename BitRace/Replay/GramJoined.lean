import BitRace.RelationRace

/-! Local obstruction for integral Gram matrices. A determinant prime
to 2, 3 and 5 rules out isolated rows and isolated pairs. -/
namespace BitRace.Relations.Volume
open Matrix Finset

variable {I : Type} [Fintype I] [DecidableEq I] {G : Matrix I I ℤ}

def Joined (G : Matrix I I ℤ) := ∀ a, ∃ b c, b ≠ a ∧ c ≠ a ∧ c ≠ b ∧
  G a b ≠ 0 ∧ (G a c ≠ 0 ∨ G b c ≠ 0)

theorem divides (G : Matrix I I ℤ) (v : I → ℤ) (i : I) (d : ℤ)
    (h : ∀ k, d ∣ (G *ᵥ v) k) : d ∣ G.det * v i := by
  have law : G.adjugate *ᵥ (G *ᵥ v) = G.det • v := by
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  change d ∣ (G.det • v) i
  rw [← law,mulVec,dotProduct]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (h k) _

theorem neighbor (sym : G.IsSymm) (diag : ∀ i, G i i = 3)
    (unit : ¬ (3:ℤ) ∣ G.det) (a : I) : ∃ b, b ≠ a ∧ G a b ≠ 0 := by
  by_contra! none
  have h := divides G (Pi.single a 1) a 3 (by
    intro k
    rw [mulVec_single_one,Matrix.col_apply]
    by_cases eq : k = a
    · subst k
      rw [diag]
    · rw [sym.apply,none k eq]
      exact dvd_zero _)
  exact unit (by simpa using h)

theorem joined (sym : G.IsSymm) (diag : ∀ i, G i i = 3)
    (off : ∀ i j, -3 ≤ G i j ∧ G i j ≤ 3)
    (two : ¬ (2:ℤ) ∣ G.det) (three : ¬ (3:ℤ) ∣ G.det) (five : ¬ (5:ℤ) ∣ G.det) :
    Joined G := by
  intro a
  obtain ⟨b,ba,edge⟩ := neighbor sym diag three a
  suffices ∃ c, c ≠ a ∧ c ≠ b ∧ (G a c ≠ 0 ∨ G b c ≠ 0) by
    obtain ⟨c,ca,cb,h⟩ := this
    exact ⟨b,c,ba,ca,cb,edge,h⟩
  by_contra! isolated
  let d := G a b
  let v : I → ℤ := Pi.single a (3:ℤ) - Pi.single b d
  have step : ∀ k, (9-d^2) ∣ (G *ᵥ v) k := by
    intro k
    change (9-d^2) ∣ G k ⬝ᵥ v
    rw [show v = Pi.single a (3:ℤ) - Pi.single b d from rfl,dotProduct_sub,dotProduct_single,
      dotProduct_single]
    by_cases ca : k = a
    · subst k
      rw [diag]
      unfold d
      exact dvd_of_eq (by ring)
    by_cases cb : k = b
    · subst k
      rw [diag,sym.apply a b]
      unfold d
      rw [mul_comm,sub_self]
      exact dvd_zero _
    obtain ⟨ha,hb⟩ := isolated k ca cb
    rw [sym.apply a k,sym.apply b k,ha,hb,zero_mul,zero_mul,sub_zero]
    exact dvd_zero _
  have claim := divides G v a _ step
  have clean : v a = 3 := by simp [v,Pi.single_eq_of_ne ba.symm]
  rw [clean] at claim
  have h : -3 ≤ d ∧ d ≤ 3 := off a b
  have ne : d ≠ 0 := edge
  obtain ⟨h₁,h₂⟩ := h
  interval_cases d <;> norm_num at claim <;> omega

end BitRace.Relations.Volume

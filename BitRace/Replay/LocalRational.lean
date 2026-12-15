import BitRace.Replay.LocalTiny

/-! Shortening a chosen linear relation over the rationals.
The cyclotomic polynomial is irreducible over Q. -/
namespace BitRace.LocalNorm.Short
open Finset Polynomial
variable {h : ℕ} {f : ℤ[X]} {u v w : ℚ[X]}

theorem rational_deg (f : ℤ[X]) : (reduce ℚ f).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from
    Int.cast_injective) _

theorem coprime (pos : 0 < h) (nz : f ≠ 0) (deg : f.natDegree < h.totient) :
    IsCoprime (reduce ℚ f) (reduce ℚ (cyclotomic h ℤ)) := by
  have e : reduce ℚ (cyclotomic h ℤ) = cyclotomic h ℚ := map_cyclotomic _ _
  have live : reduce ℚ f ≠ 0 := (Polynomial.map_ne_zero_iff
    (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)).mpr nz
  rw [e, isCoprime_comm,(cyclotomic.irreducible_rat pos).coprime_iff_not_dvd]
  intro dv
  have bound := natDegree_le_of_dvd dv live
  rw [rational_deg,natDegree_cyclotomic] at bound
  omega

theorem degree_cap (pos : 0 < v.natDegree) (le : u.natDegree < v.natDegree)
    (small : w.natDegree ≤ 1) (cp : IsCoprime u v) :
    ∃ P Q : ℚ[X], P*u+Q*v=w ∧ P.natDegree < v.natDegree ∧ Q.natDegree ≤ v.natDegree := by
  obtain ⟨A,B,e⟩ := cp
  let P := A*w%v
  let Q := B*w+(A*w/v)*u
  have h : P*u+Q*v=w := by
    have identity := EuclideanDomain.mod_add_div (A*w) v
    unfold P Q
    linear_combination w*e + u*identity
  have p : P.natDegree < v.natDegree := natDegree_mod_lt _ pos.ne'
  refine ⟨P,Q,h,p,?_⟩
  by_cases eq : Q=0
  · simp [eq]
  have vn : v ≠ 0 := by rintro rfl;simp at pos
  have low : Q*v=w-P*u := by rw [← h];ring
  have end' : (Q*v).natDegree ≤ max w.natDegree (P*u).natDegree := by
    exact low.symm ▸ natDegree_sub_le _ _
  rw [natDegree_mul eq vn] at end'
  have up := natDegree_mul_le (p := P) (q := u)
  omega

theorem bezout (pos : 0 < h) (nz : f ≠ 0) (deg : f.natDegree < h.totient) (r : ℕ) :
    ∃ P Q : ℚ[X],
      P*reduce ℚ f+Q*reduce ℚ (cyclotomic h ℤ)=reduce ℚ (X-C (r:ℤ)) ∧
      P.natDegree < h.totient ∧ Q.natDegree ≤ h.totient := by
  have d := (rational_deg (cyclotomic h ℤ)).trans (natDegree_cyclotomic _ _)
  have lo : 0 < (reduce ℚ (cyclotomic h ℤ)).natDegree := by rw [d];omega
  have lt : (reduce ℚ f).natDegree < (reduce ℚ (cyclotomic h ℤ)).natDegree := by
    rwa [d,rational_deg]
  have one : (reduce ℚ (X-C (r:ℤ))).natDegree ≤ 1 := by
    rw [rational_deg,natDegree_X_sub_C]
  obtain ⟨P,Q,ok,p,q⟩ := degree_cap lo lt one (coprime pos nz deg)
  exact ⟨P,Q,ok,p.trans_eq d,q.trans_eq d⟩

end BitRace.LocalNorm.Short

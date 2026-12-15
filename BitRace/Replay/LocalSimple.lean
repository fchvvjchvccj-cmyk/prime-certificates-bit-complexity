import BitRace.LiftingRace

/-! The coefficient pair selects exactly one zero among the
primitive roots. No discriminant or factorization of n is needed. -/
namespace BitRace.LocalNorm
open Polynomial Finset
variable {K : Type} [Field K] {S : Finset K} {g : K → K} {x : K}

noncomputable def values (S : Finset K) (g : K → K) := ∏ y ∈ S, (X-C (g y))

theorem at_zero (S : Finset K) (g : K → K) :
    (values S g).coeff 0 = 0 ↔ ∃ y ∈ S, g y = 0 := by
  rw [coeff_zero_eq_eval_zero,values,eval_prod,prod_eq_zero_iff]
  simp

theorem simple_at (inS : x ∈ S) (ok : g x = 0) :
    (values S g).coeff 1 ≠ 0 ↔ ∀ y ∈ S, g y = 0 → y = x := by
  classical
  have e : values S g = X * values (S.erase x) g := by
    unfold values
    rw [← mul_prod_erase S _ inS,ok,map_zero,sub_zero]
  rw [e,coeff_X_mul,Ne,at_zero]
  constructor
  · intro no y hy eq
    by_contra different
    exact no ⟨y,mem_erase.mpr ⟨different,hy⟩,eq⟩
  · rintro unique ⟨y,hy,eq⟩
    exact (mem_erase.mp hy).1 (unique y (mem_erase.mp hy).2 eq)

theorem alone (S : Finset K) (g : K → K) :
    (values S g).coeff 0 = 0 ∧ (values S g).coeff 1 ≠ 0 ↔
      ∃ x ∈ S, g x = 0 ∧ ∀ y ∈ S, g y = 0 → y = x := by
  constructor
  · rintro ⟨zero,nz⟩
    obtain ⟨x,mem,hit⟩ := (at_zero S g).mp zero
    exact ⟨x,mem,hit,(simple_at mem hit).mp nz⟩
  · rintro ⟨x,mem,hit,unique⟩
    exact ⟨(at_zero S g).mpr ⟨x,mem,hit⟩,(simple_at mem hit).mpr unique⟩

end BitRace.LocalNorm

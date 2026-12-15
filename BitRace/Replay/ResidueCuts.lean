import BitRace.Replay.ResidueSteps

/-! Existence of a short set of samples. Real roots are used only
to prove this bound; the finite check uses integer arithmetic. -/
namespace BitRace.ClassBox
open Finset Polynomial
variable {P : ℤ[X]} {d l b i x u v : ℕ}

noncomputable def realForm (P : ℤ[X]) := P.map (Int.castRingHom ℝ)
noncomputable def stops (P : ℤ[X]) :=
  (realForm P).roots.toFinset.image fun r => ⌊r⌋₊

theorem real_at (P : ℤ[X]) (x : ℕ) :
    (realForm P).eval (x:ℝ) = ((P.eval (x:ℤ) : ℤ) : ℝ) := by
  have e : (x:ℝ) = (Int.castRingHom ℝ) (x:ℤ) := by simp
  rw [realForm,e,eval_map,eval₂_at_apply]
  rfl

theorem few (P : ℤ[X]) : (stops P).card ≤ P.natDegree :=
  card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans natDegree_map_le))

theorem strict (nz : P ≠ 0) (lo : u ≤ v)
    (skip : ∀ x ∈ stops P, u ≤ x → x ≤ v → False) :
    0 < P.eval (u:ℤ)*P.eval (v:ℤ) := by
  have ne : realForm P ≠ 0 := (Polynomial.map_ne_zero_iff
      (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective)).mpr nz
  have none (t : ℝ) (ht : t ∈ Set.Icc (u:ℝ) (v:ℝ)) (eq : (realForm P).eval t = 0) : False := by
    have mem : ⌊t⌋₊ ∈ stops P := mem_image.mpr ⟨t,Multiset.mem_toFinset.mpr
      ((mem_roots ne).mpr eq),rfl⟩
    have hi := Nat.floor_mono ht.2
    rw [Nat.floor_natCast] at hi
    exact skip _ mem (Nat.le_floor ht.1) hi
  by_contra! bad
  have le : (u:ℝ) ≤ v := by exact_mod_cast lo
  have atMost : (realForm P).eval (u:ℝ)*(realForm P).eval (v:ℝ) ≤ 0 := by
    rw [real_at,real_at]
    exact_mod_cast bad
  rcases mul_nonpos_iff.mp atMost with h|h
  · obtain ⟨t,h₁,h₂⟩ := intermediate_value_Icc' le (realForm P).continuous.continuousOn
      (show (0:ℝ) ∈ _ from ⟨h.2,h.1⟩)
    exact none t h₁ h₂
  · obtain ⟨t,h₁,h₂⟩ := intermediate_value_Icc le (realForm P).continuous.continuousOn
      (show (0:ℝ) ∈ _ from ⟨h.1,h.2⟩)
    exact none t h₁ h₂

noncomputable def marks (P : ℤ[X]) (d : ℕ) : Finset ℕ :=
  (range (d+1)).biUnion fun i => stops (step^[i] P)

theorem descends (deg : P.natDegree ≤ d) (hi : i ≤ d) : (step^[i] P).natDegree ≤ d-i := by
  induction i generalizing P d with
  | zero => simpa using deg
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have diff : (step P).natDegree ≤ d-1 := drops (by omega)
    exact (ih diff (by omega)).trans (by omega)

theorem total (deg : P.natDegree ≤ 16) : (marks P 16).card ≤ 136 := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ i ∈ range 17, (16-i) := by
      apply sum_le_sum
      intro i hi
      exact (few _).trans (descends deg (by have := mem_range.mp hi;omega))
    _ = 136 := by decide +kernel

theorem on_gap (nz : P ≠ 0) (lo : u ≤ v)
    (skip : ∀ x ∈ marks P d, u ≤ x → x ≤ v → False) :
    Steady P d u v ∧ 0 < P.eval (u:ℤ)*P.eval (v:ℤ) := by
  have lift (i : ℕ) (hi : i ≤ d) (ne : step^[i] P ≠ 0) :
      0 < (step^[i] P).eval (u:ℤ)*(step^[i] P).eval (v:ℤ) := by
    apply strict ne lo
    intro x hx
    exact skip x (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),hx⟩)
  refine ⟨?_,lift 0 (Nat.zero_le d) nz⟩
  intro i hi
  by_cases zero : step^[i] P = 0
  · simp [zero]
  exact (lift i hi zero).le

end BitRace.ClassBox

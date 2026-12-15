import CubicShift

/-! 私有素因子给出的自由坐标、整类覆盖下界与短区间二阶矩。 -/
namespace BitRace.Triad
open Finset

theorem independentRows {I G : Type*} [Fintype I] [DecidableEq I] [CommGroup G]
    (K : Subgroup G) (f : G →* (I → Multiplicative (ZMod 3)))
    (free : ∀ i : I, ∀ t : Multiplicative (ZMod 3), ∃ u ∈ K,
      ∀ j, f u j = if i=j then t else 1) (x : G) :
    ∃ y ∈ K, f (x*y)=1 := by
  choose u hu he using free
  rw [localCoset]
  refine ⟨∏ i, u i ((f x i)⁻¹),K.prod_mem (fun i _ => hu i _),?_⟩
  rw [map_prod]
  ext j
  simp [Finset.prod_apply,he]

theorem progressionSize (C : Finset ℕ) (X R m : ℕ) (rp : 0 < R) (rm : R ≤ m)
    (lim : ∀ x ∈ C, x≤X) (same : ∀ x ∈ C, ∀ y ∈ C, x ≡ y [MOD m]) :
    C.card ≤ X/R+1 := by
  have h : C.card ≤ (range (X/R+1)).card := by
    apply card_le_card_of_injOn (fun x => x/m)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le
        (le_trans (Nat.div_le_div_right (lim x hx)) (Nat.div_le_div_left rm rp)))
    intro x hx y hy eq
    change x/m=y/m at eq
    have e : x%m=y%m := same x hx y hy
    have a := Nat.mod_add_div x m
    rw [e,eq,Nat.mod_add_div] at a
    exact a.symm
  simpa using h

theorem coverCost {I : Type*} (J : Finset I) (C : Finset ℕ) (boxes : I → Finset ℕ)
    {B : ℕ} (inside : C ⊆ J.biUnion boxes)
    (cap : ∀ i ∈ J, (boxes i).card ≤ B) :
    C.card ≤ J.card*B := by
  calc
    _ ≤ _ := card_le_card inside
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _i ∈ J, B := sum_le_sum cap
    _ = _ := by simp

theorem energyCut {W P h : ℕ} (A : ℕ → ℝ) (small : h≤P)
    (lip : ∀ i < h, A 0 - 2*i ≤ A i)
    (room : 1000*h ≤ W)
    (energy : (∑ i ∈ range P, (A i)^2) < (h:ℝ)*((W:ℝ)/125)^2) :
    A 0 < (W:ℝ)/100 := by
  by_contra! bad
  have a : (∑ _i ∈ range h, ((W:ℝ)/125)^2) ≤ ∑ i ∈ range h, (A i)^2 := by
    apply sum_le_sum
    intro i hi
    have l := mem_range.mp hi
    have t : 1000*(i:ℝ) ≤ W := by exact_mod_cast (by omega : 1000*i≤W)
    have b := lip i l
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have b := sum_le_sum_of_subset_of_nonneg (f:=fun i => (A i)^2) (range_mono small)
    (fun _ _ _ => sq_nonneg _)
  have c := a.trans b
  rw [sum_const,card_range,nsmul_eq_mul] at c
  exact (not_le_of_gt energy) c

end BitRace.Triad

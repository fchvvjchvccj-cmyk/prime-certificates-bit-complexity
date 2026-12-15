import BitRace.EF.Criterion.PairRate
import BitRace.Replay.Composite.Bookend

/-! 全字域保留的可变阶成功率。实际后端和每次成功、失败的费用分别作为前提。 -/
namespace BitRace.Replay.Composite.ShortWord.Bookend

open Finset BitRace.EF.Criterion BitRace.EF.Criterion.LargeOrder

variable {p w : ℕ} {T : Tree}

noncomputable def failures (p w : ℕ) : Finset (Word w) := by
  classical
  exact univ.filter fun i => ¬ Pass p (base w i.val)

theorem count (hp : p.Prime) (hb : 2048 ≤ p.size) (hw : w = width p.size) :
    (failures p w).card*(8*p.size) ≤ 2^w := by
  classical
  have ht : 3 ≤ w := by unfold width at hw; omega
  let f (i : Word w) := base w i.val
  have hf : Function.Injective f := fun i j h => Fin.ext (inject ht i.isLt j.isLt h)
  rw [← card_image_of_injective _ hf]
  apply Tuples.rate hp hb hw
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact lt_of_lt_of_le (by positivity) (range ht i.isLt).1
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (range ht i.isLt).2.1
  · intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2

theorem rate (hp : p.Prime) (hb : 2048 ≤ p.size) (hw : w = width p.size)
    (hr : ∀ i : Word w, Pass p (base w i.val) → T.accept (tape w i) = true) :
    1 - 1/(8*(p.size:ℚ)) ≤ T.mass := by
  classical
  have hh : (failures p w).card ≤ 2^w := by simpa using card_le_univ (failures p w)
  have hz : (∑ z ∈ (failures p w)ᶜ.image (tape w), weight z) =
      1 - ((failures p w).card:ℚ)/2^w := by
    rw [sum_image (tape_inj w).injOn]
    simp only [weight, LargeOrder.length, sum_const, card_compl, nsmul_eq_mul, Fintype.card_fin,
      Nat.cast_sub hh, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have h₁ : ((failures p w).card:ℚ)/2^w ≤ 1/(8*(p.size:ℚ)) := by
    have ht : (0:ℚ) < p.size := by exact_mod_cast (show 0 < p.size by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast count hp hb hw
  refine (sub_le_sub_left h₁ 1).trans ?_
  rw [← hz,Tree.mass]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold weight; positivity)
  intro z hz'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz'
  have ha := hr i (by by_contra h; exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i,h⟩))
  exact mem_filter.mpr ⟨Tree.accepted_leaf ha,ha⟩

theorem pays (hp : p.Prime) (hb : 2048 ≤ p.size) (hw : w = width p.size)
    (hr : ∀ i : Word w, Pass p (base w i.val) → T.accept (tape w i) = true)
    (good : ∀ z ∈ T.good, T.cost z + p.size ≤ CM.U p.size)
    (bad : ∀ z ∈ T.bad, T.cost z ≤ CM.U p.size) : T.Pays p.size := by
  have hm := rate hp hb hw hr
  have ht : (1:ℚ) ≤ p.size := by exact_mod_cast (show 1 ≤ p.size by omega)
  have hx : 1-T.mass ≤ 1/(8*(p.size:ℚ)) := by linarith
  have hl : (1:ℚ)/2 ≤ T.mass := by
    have h : (1:ℚ)/(8*p.size) ≤ 1/2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  apply Tree.pays_of_bounds (s := (CM.U p.size:ℚ)-p.size) (f := CM.U p.size)
  · intro z hz
    rw [le_sub_iff_add_le]
    exact_mod_cast good z hz
  · intro z hz
    exact_mod_cast bad z hz
  · have hu : (CM.U p.size:ℚ) ≤ (p.size:ℚ)^2 := by
      exact_mod_cast CM.U_le_square (by omega : 65 ≤ p.size)
    have hpos : (0:ℚ) < p.size := by linarith
    calc
      _ ≤ 1/(8*(p.size:ℚ))*CM.U p.size := mul_le_mul_of_nonneg_right hx (by positivity)
      _ ≤ 1/(8*(p.size:ℚ))*(p.size:ℚ)^2 := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (p.size:ℚ)/8 := by field_simp
      _ < T.mass * (CM.U p.size - ((CM.U p.size:ℚ) - p.size)) := by nlinarith

#print axioms count
#print axioms rate
#print axioms pays

end BitRace.Replay.Composite.ShortWord.Bookend

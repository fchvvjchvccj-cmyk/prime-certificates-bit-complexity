import BitRace.OffsetRace

/-! An exact second moment over a residue ring. Only differences of
indices need to be units. The modulus may have repeated factors. -/
namespace BitRace.ShortSeeds
open Finset

variable {M T : ℕ} [NeZero M] {f : ZMod M → ℚ}

def Seeds (M T : ℕ) := ∀ i, 0 < i → i ≤ T → i.Coprime M
def mass (f : ZMod M → ℚ) := ∑ z, f z^2

noncomputable def run (T : ℕ) (f : ZMod M → ℚ) (c x : ZMod M) :=
  ∑ i ∈ range T, f (x+c*((i:ZMod M)+1))

omit [NeZero M] in
theorem difference (unit : Seeds M T) {i j : ℕ} (a : i < T) (b : j < T) (ne : j ≠ i) :
    IsUnit (((j:ZMod M)+1)-(i+1)) := by
  rw [add_sub_add_right_eq_sub]
  rcases lt_or_gt_of_ne ne with lt|lt
  · rw [← neg_sub,← Nat.cast_sub lt.le]
    exact ((ZMod.isUnit_iff_coprime _ _).mpr (unit _ (by omega) (by omega))).neg
  · rw [← Nat.cast_sub lt.le]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (unit _ (by omega) (by omega))

theorem cross {a b : ZMod M} (line : ∀ z, ∑ c, f (z+c*(b-a)) = 0) :
    ∑ c, ∑ x, f (x+c*a)*f (x+c*b) = 0 := by
  have sh (c : ZMod M) :
      ∑ x, f (x+c*a)*f (x+c*b) = ∑ z, f z*f (z+c*(b-a)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (c*a)) (fun z => f z*f (z+c*(b-a)))]
    exact sum_congr rfl fun x _ => by
      change _ = f (x+c*a)*f (x+c*a+c*(b-a))
      rw [show x+c*a+c*(b-a) = x+c*b by ring]
  simp_rw [sh]
  rw [sum_comm]
  refine sum_eq_zero fun z _ => ?_
  rw [← mul_sum]
  rw [line,mul_zero]

theorem mix (mean : ∑ z, f z = 0) {a b : ZMod M} (unit : IsUnit (b-a)) :
    ∑ c, ∑ x, f (x+c*a)*f (x+c*b) = 0 := by
  apply cross
  intro z
  have h : ∑ c, f (z+c*(b-a)) = ∑ x, f x :=
    Fintype.sum_bijective _ ((AddGroup.addLeft_bijective z).comp unit.unit.mulRight_bijective)
      _ _ fun _ => by simp
  rw [h,mean]

theorem diag (f : ZMod M → ℚ) (a : ZMod M) :
    ∑ c, ∑ x, f (x+c*a)*f (x+c*a) = M * mass f := by
  have h (c : ZMod M) : ∑ x, f (x+c*a)*f (x+c*a) = mass f := by
    simp only [← sq]
    exact Equiv.sum_comp (Equiv.addRight (c*a)) (fun z => f z^2)
  simp only [h,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

theorem moment (zero : ∀ i < T, ∀ j < T, j ≠ i →
      ∀ z : ZMod M, ∑ c, f (z+c*(((j:ZMod M)+1)-(i+1))) = 0) :
    ∑ c, ∑ x, run T f c x ^ 2 = T * (M * mass f) := by
  let u (i : ℕ) : ZMod M := i+1
  have expand (c x : ZMod M) :
      run T f c x ^ 2 = ∑ i ∈ range T, ∑ j ∈ range T, f (x+c*u i)*f (x+c*u j) := by
    rw [run,sq,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  calc
    _ = ∑ c, ∑ i ∈ range T, ∑ j ∈ range T, ∑ x, f (x+c*u i)*f (x+c*u j) := by
      apply sum_congr rfl
      intro c _
      simp_rw [expand]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ range T, ∑ j ∈ range T, ∑ c, ∑ x, f (x+c*u i)*f (x+c*u j) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ _i ∈ range T, M * mass f := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_eq_single_of_mem i hi (fun j hj h =>
        cross (zero i (mem_range.mp hi) j (mem_range.mp hj) h))]
      exact diag f _
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem total (unit : Seeds M T) (mean : ∑ z, f z = 0) :
    ∑ c, ∑ x, run T f c x ^ 2 = T * (M * mass f) := by
  apply moment
  intro i hi j hj ne z
  have live := difference unit hi hj ne
  exact (Fintype.sum_bijective _ ((AddGroup.addLeft_bijective z).comp live.unit.mulRight_bijective)
      _ f (fun _ => by simp)).trans mean

end BitRace.ShortSeeds

import BitRace.GramRace

/-! An elementary second moment on a finite field. All multipliers,
including zero, are used in the upper bound. -/
namespace BitRace.Offset.Moment
open Finset

variable {F : Type} [Field F] [Fintype F] {f : F → ℚ}

def mass (f : F → ℚ) := ∑ z, f z ^ 2
def sample (f : F → ℚ) (A : Finset F) (c x : F) := ∑ i ∈ A, f (x+c*i)

theorem shift (f : F → ℚ) (i j c : F) :
    ∑ x, f (x+c*i)*f (x+c*j) = ∑ z, f z*f (z+c*(j-i)) := by
  rw [← Equiv.sum_comp (Equiv.addRight (c*i)) (fun z => f z*f (z+c*(j-i)))]
  exact sum_congr rfl fun x _ => by
    change _ = f (x+c*i)*f (x+c*i+c*(j-i))
    rw [show x+c*i+c*(j-i) = x+c*j by ring]

theorem cross (mean : ∑ x, f x = 0) {i j : F} (ne : j ≠ i) :
    ∑ c, ∑ x, f (x+c*i)*f (x+c*j) = 0 := by
  simp_rw [shift f i j]
  rw [sum_comm]
  refine sum_eq_zero fun z _ => ?_
  rw [← mul_sum]
  have h : ∑ c, f (z+c*(j-i)) = ∑ x, f x :=
    Equiv.sum_comp ((Equiv.mulRight₀ (j-i) (sub_ne_zero.mpr ne)).trans (Equiv.addLeft z)) f
  rw [h,mean,mul_zero]

theorem diagonal (f : F → ℚ) (i : F) :
    ∑ c, ∑ x, f (x+c*i)*f (x+c*i) = Fintype.card F * mass f := by
  simp_rw [shift f i i,sub_self,mul_zero,add_zero,← sq]
  rw [sum_const,card_univ,nsmul_eq_mul]
  rfl

omit [Fintype F] in
theorem expand (A : Finset F) (f : F → ℚ) (c x : F) :
    sample f A c x ^ 2 = ∑ i ∈ A, ∑ j ∈ A, f (x+c*i)*f (x+c*j) := by
  rw [sample,sq,sum_mul]
  exact sum_congr rfl fun _ _ => mul_sum _ _ _

theorem total (mean : ∑ x, f x = 0) (A : Finset F) :
    ∑ c, ∑ x, sample f A c x ^ 2 = A.card * (Fintype.card F * mass f) := by
  calc
    _ = ∑ c, ∑ i ∈ A, ∑ j ∈ A, ∑ x, f (x+c*i)*f (x+c*j) := by
      apply sum_congr rfl
      intro c _
      simp_rw [expand]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ A, ∑ j ∈ A, ∑ c, ∑ x, f (x+c*i)*f (x+c*j) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ _i ∈ A, Fintype.card F * mass f := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_eq_single_of_mem i hi (fun j _ h => cross mean h)]
      exact diagonal f i
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end BitRace.Offset.Moment

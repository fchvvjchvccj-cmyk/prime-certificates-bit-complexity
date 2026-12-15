import BitRace.Replay.OffsetMoment

/-! A large additive rectangle inside a multiplicative coset forces
the power map to be trivial. No unproved character sum bound is used. -/
namespace BitRace.Offset.Moment
open Finset

variable {F : Type} [Field F] [Fintype F] {f : F → ℚ} {A B : Finset F} {y : F}

theorem local_lower (zero : f 0 = 0)
    (pattern : ∀ c, ∀ i ∈ A, ∀ j ∈ B, f (c*(j+i)) = f (c*y)) (c : F) :
    B.card * ((A.card:ℚ) * f (c*y))^2 ≤ ∑ x, sample f A c x ^ 2 := by
  classical
  by_cases hc : c = 0
  · rw [hc,zero_mul,zero,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sum_nonneg fun x _ => sq_nonneg _
  let u (b : F) := c*b
  have inj : Function.Injective u := fun _ _ eq => mul_left_cancel₀ hc eq
  calc
    _ = ∑ _j ∈ B, ((A.card:ℚ) * f (c*y))^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ x ∈ B.image u, sample f A c x ^ 2 := by
      rw [sum_image inj.injOn]
      refine sum_congr rfl fun j hj => ?_
      have h : sample f A c (u j) = (A.card:ℚ) * f (c*y) := by
        calc
          _ = ∑ _i ∈ A, f (c*y) := sum_congr rfl fun i hi => by
            rw [show u j+c*i = c*(j+i) by rw [mul_add],pattern c i hi j hj]
          _ = _ := by rw [sum_const,nsmul_eq_mul]
      rw [h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem rectangle (zero : f 0 = 0) (mean : ∑ x, f x = 0)
    (massive : 0 < mass f) (hy : y ≠ 0)
    (pattern : ∀ c, ∀ i ∈ A, ∀ j ∈ B, f (c*(j+i)) = f (c*y)) :
    A.card * B.card ≤ Fintype.card F := by
  by_cases ha : A.card = 0
  · simp [ha]
  have le := sum_le_sum (s := univ) fun c _ => local_lower zero pattern c
  have scale : ∑ c, f (c*y)^2 = mass f :=
    Equiv.sum_comp (Equiv.mulRight₀ y hy) (fun x => f x^2)
  simp only [mul_pow] at le
  rw [← mul_sum,← mul_sum,scale,total mean] at le
  have pos : 0 < (A.card:ℚ) * mass f := by positivity
  suffices (A.card:ℚ)*B.card ≤ Fintype.card F by exact_mod_cast this
  apply le_of_mul_le_mul_right _ pos
  nlinarith only [le]

variable [DecidableEq F]

def contrast (u : F) (D : ℕ) (x : F) : ℚ :=
  (if x^D = 1 then 1 else 0) - (if (u*x)^D = 1 then 1 else 0)

theorem trivial (D : ℕ) (hy : y ≠ 0) (cover : Fintype.card F < A.card * B.card)
    (rows : ∀ i ∈ A, ∀ j ∈ B, (j+i)^D = y^D) :
    ∀ u : F, u ≠ 0 → u^D = 1 := by
  intro u hu
  by_contra bad
  let f := contrast u D
  have zero : f 0 = 0 := by simp [f,contrast]
  have mean : ∑ x, f x = 0 := by
    simp only [f,contrast,sum_sub_distrib,sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.mulLeft₀ u hu) (fun z => if z^D = 1 then (1:ℚ) else 0)).symm
  have big : 0 < mass f := by
    have one : f 1 = 1 := by simp [f,contrast,bad]
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨1,mem_univ _,by rw [one];norm_num⟩
  apply cover.not_ge
  apply rectangle zero mean big hy
  intro c i hi j hj
  simp only [f,contrast,mul_pow,rows i hi j hj]

end BitRace.Offset.Moment

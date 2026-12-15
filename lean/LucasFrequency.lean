import LucasPacket

/-! 主项保留旧事件的真实质量，仅在新频率非零时调用相消。 -/
namespace LucasFrequency
open Finset

theorem joint {I J Z : Type*} (s : Finset Z) (a : Finset I) (b : Finset J)
    (u v : Z → ℂ) (m : ℂ) (c : I → ℂ) (d : J → ℂ)
    (f : I → Z → ℂ) (g : J → Z → ℂ)
    (old : ∀ z ∈ s, u z = ∑ i ∈ a, c i*f i z)
    (new : ∀ z ∈ s, v z = m + ∑ j ∈ b, d j*g j z)
    (E : ℝ) (pos : 0 ≤ E)
    (weil : ∀ i ∈ a, ∀ j ∈ b, ‖∑ z ∈ s, f i z*g j z‖ ≤ E) :
    ‖(∑ z ∈ s, u z*v z) - (∑ z ∈ s, u z)*m‖ ≤
      ((∑ i ∈ a, ‖c i‖)*(∑ j ∈ b, ‖d j‖))*E := by
  have e : (∑ z ∈ s, u z*v z) - (∑ z ∈ s, u z)*m =
      ∑ w ∈ a ×ˢ b, c w.1*d w.2*(∑ z ∈ s, f w.1 z*g w.2 z) := by
    simp only [mul_sum]
    rw [sum_comm (s := a ×ˢ b),sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro z hz
    rw [← mul_sub,new z hz,add_sub_cancel_left,old z hz,sum_mul_sum,sum_product]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [e]
  refine LucasPacket.oscillation (a ×ˢ b) (fun w => c w.1*d w.2)
    (fun w => ∑ z ∈ s, f w.1 z*g w.2 z) ((∑ i ∈ a, ‖c i‖)*(∑ j ∈ b, ‖d j‖)) E ?_ ?_ pos
  · simp only [sum_product,norm_mul,sum_mul_sum,le_refl]
  · intro w hw
    exact weil _ (mem_product.mp hw).1 _ (mem_product.mp hw).2

/-- 历史最高值刷新一次至多增加 f 个二进制数量级。 -/
theorem recordStep (h k f : ℕ) (step : k ≤ h*2^f) :
    max h k ≤ h * (2^f)^(decide (h < k)).toNat := by
  by_cases e : h < k
  · simpa [e,max_eq_right e.le] using step
  simp [e,max_eq_left (le_of_not_gt e)]

/-- 据实记录刷新次数，允许夹杂下降与任意多的不增长步骤。 -/
inductive History (f : ℕ) : ℕ → ℕ → List Bool → Prop
  | nil (h : ℕ) : History f h h []
  | cons {h k y : ℕ} {xs : List Bool} (step : k ≤ h*2^f)
      (tail : History f (max h k) y xs) :
      History f h y (decide (h < k)::xs)

theorem growth {f h y : ℕ} {xs : List Bool} (a : History f h y xs) :
    y ≤ h * (2^f)^xs.count true := by
  induction a with
  | nil => simp
  | @cons h k y xs step _ ih =>
    have r := ih.trans (Nat.mul_le_mul_right _ (recordStep h k f step))
    rw [mul_assoc,← pow_add] at r
    by_cases e : h < k <;> simpa [e,List.count_cons,add_comm] using r

end LucasFrequency

import CubicCover

/-! 用立方根的两个坐标限制同一个约化因子的参数数目。 -/
namespace BitRace.Triad
open Finset

variable {K : Type*} [Field K]

private theorem cubeChoices (w c : K) (hw : w^2+w+1=0) (s : Finset K)
    (hs : ∀ a ∈ s, a^3=c) : s.card ≤ 3 := by
  classical
  rcases s.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · simp [h]
  have inc : s ⊆ {x,w*x,w^2*x} := by
    intro a ha
    have e : (a-x)*(a-w*x)*(a-w^2*x)=0 := by
      linear_combination (hs a ha) - (hs x hx) +
        (-a^2*x+a*x^2*w-x^3*(w-1))*hw
    simp only [mul_eq_zero,sub_eq_zero] at e
    simp only [mem_insert,mem_singleton]
    tauto
  exact (card_le_card inc).trans (by
    have u := card_insert_le x {w*x,w^2*x}
    have v := card_insert_le (w*x) {w^2*x}
    rw [card_singleton] at v
    omega)

theorem twoRoots (w c d : K) (hw : w^2+w+1=0) (s : Finset ℕ) (f g : ℕ → K)
    (hf : ∀ i ∈ s, (f i)^3=c) (hg : ∀ i ∈ s, (g i)^3=d)
    (sep : ∀ i ∈ s, ∀ j ∈ s, f i = f j → g i = g j → i=j) :
    s.card ≤ 9 := by
  classical
  have bound (a : ℕ → K) (z : K) (h : ∀ i ∈ s, (a i)^3=z) :
      (s.image a).card ≤ 3 := by
    apply cubeChoices w z hw
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h i hi
  have he : s.card ≤ ((s.image f) ×ˢ (s.image g)).card := by
    apply card_le_card_of_injOn (fun i => (f i,g i))
    · exact fun i hi => mem_product.mpr ⟨mem_image_of_mem f hi,mem_image_of_mem g hi⟩
    intro i hi j hj e
    exact sep i hi j hj (congrArg Prod.fst e) (congrArg Prod.snd e)
  rw [card_product] at he
  exact he.trans (Nat.mul_le_mul (bound f c hf) (bound g d hg))

theorem recoverPair {w x y a b : K} (hw : w≠w^2)
    (f : x+y*w=a+b*w) (g : x+y*w^2=a+b*w^2) : x=a ∧ y=b := by
  have e : (y-b)*(w-w^2)=0 := by linear_combination f-g
  have u := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hw))
  subst b
  exact ⟨add_right_cancel f,rfl⟩

theorem liftSmall {x y n : ℤ} (h : x ≡ y [ZMOD n]) (small : |x-y| < n) : x=y := by
  have t : n ∣ x-y := Int.modEq_iff_dvd.mp h.symm
  by_contra bad
  have ha : n ∣ |x-y| := by
    rcases le_total 0 (x-y) with l | l
    · rwa [abs_of_nonneg l]
    · rw [abs_of_nonpos l]
      exact dvd_neg.mpr t
  have hh := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr bad)) ha
  omega

theorem shiftCollision {n z s : K} (hn : n ≠ 0) (hs : s ≠ 0)
    (hz : (1+n*z)^2-n*(1+n*z)+n^2=0)
    (ht : (1+n*(z+s))^2-n*(1+n*(z+s))+n^2=0) : s^2+3=0 := by
  have h : 2*(1+n*z)-n+n*s=0 := by
    apply mul_left_cancel₀ (mul_ne_zero hn hs)
    rw [mul_zero]
    linear_combination ht-hz
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  rw [mul_zero]
  linear_combination 4*hz+(n*s-(2*(1+n*z)-n))*h

end BitRace.Triad

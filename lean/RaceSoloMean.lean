import RaceSoloRate

/-! 只用约数个数的均值。无需对随机字进行光滑性判定或分解。 -/
namespace BitRace.PlusTrace.Solo
open Finset
def tau (x : ℕ) := x.divisors.card

theorem mean (X : ℕ) : ∑ x ∈ Icc 1 X, tau x ≤ ∑ d ∈ Icc 1 X, X/d := by
  calc
    _ = ∑ x ∈ Icc 1 X, ∑ d ∈ Icc 1 X, if d ∣ x then 1 else 0 := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
      rw [sum_boole,Nat.cast_id]
      have he : x.divisors = (Icc 1 X).filter (· ∣ x) := by
        ext d
        rw [Nat.mem_divisors,mem_filter,mem_Icc]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 h₁,(Nat.le_of_dvd h₁ h.1).trans h₂⟩,h.1⟩,
          fun h => ⟨h.2,by omega⟩⟩
      rw [tau,he]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro d _
      rw [sum_boole,Nat.cast_id]
      have hs : (Icc 1 X).filter (d ∣ ·) ⊆ multiples X d := by
        intro a ha
        exact multiple (mem_filter.mp ha).1 (mem_filter.mp ha).2
      apply (card_le_card hs).trans
      apply card_image_le.trans
      simp [Nat.card_Icc]

theorem harmonic (w : ℕ) :
    ∑ d ∈ Icc 1 (2^w), (2:ℕ)^w/d ≤ 2^w*(w+1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    let X := 2^w
    change ∑ d ∈ Icc 1 X, X/d ≤ X*(w+1) at ih
    rw [pow_succ]
    have hd : Disjoint (Icc 1 X) (Icc (X+1) (X*2)) := by
      apply disjoint_left.mpr
      intro d hl hr
      simp only [mem_Icc] at hl hr
      omega
    have he : Icc 1 (X*2)=Icc 1 X ∪ Icc (X+1) (X*2) := by
      ext d
      simp only [mem_union,mem_Icc]
      omega
    change ∑ d ∈ Icc 1 (X*2), X*2/d ≤ X*2*(w+1+1)
    rw [he,sum_union hd]
    have h₁ : (∑ d ∈ Icc 1 X, X*2/d) ≤ 2*(∑ d ∈ Icc 1 X, X/d) + X := by
      calc
        _ ≤ ∑ d ∈ Icc 1 X, (2*(X/d)+1) := by
          apply sum_le_sum
          intro d h
          have hp := (mem_Icc.mp h).1
          have hh := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (X/d))
          apply Nat.le_of_lt_succ
          rw [Nat.div_lt_iff_lt_mul hp]
          nlinarith
        _ = _ := by simp [sum_add_distrib,mul_sum,Nat.card_Icc]
    have h₂ : (∑ d ∈ Icc (X+1) (X*2), X*2/d) ≤ X := by
      calc
        _ ≤ ∑ _ ∈ Icc (X+1) (X*2), (1:ℕ) := by
          apply sum_le_sum
          intro d h
          have := (mem_Icc.mp h).1
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ((Nat.succ_pos X).trans_le this)).mpr (by change X*2<2*d;omega))
        _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Icc,mul_one];rw [Nat.mul_two, Nat.add_sub_add_right, Nat.add_sub_cancel]
    nlinarith only [ih,h₁,h₂]

theorem expensive {A w : ℕ} (S : Finset ℕ) (hs : S ⊆ Icc 1 (2^w))
    (ht : ∀ x ∈ S, 2*A*(w+1) ≤ tau x) : 2*A*S.card ≤ 2^w := by
  have hl := (sum_le_sum ht).trans ((sum_le_sum_of_subset hs).trans
    ((mean _).trans (harmonic w)))
  rw [sum_const,smul_eq_mul] at hl
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos w)
  nlinarith only [hl]

end BitRace.PlusTrace.Solo

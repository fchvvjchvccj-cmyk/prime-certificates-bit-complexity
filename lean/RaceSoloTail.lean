import RaceSoloTest

/-! 大公因数点对的尾界。用整数除法望远镜求和，计数中不引入实对数。 -/
namespace BitRace.PlusTrace.Solo
open Finset
variable {X d K a b c e : ℕ}

theorem recover (ha : 0<a) (hc : 0<c) (he : a*e=b*c)
    (hg : a.gcd b=c.gcd e) : a=c ∧ b=e := by
  have h : a*c.gcd e=c*a.gcd b := by
    rw [← Nat.gcd_mul_left,← Nat.gcd_mul_left,he,mul_comm b c,mul_comm a c]
  rw [← hg] at h
  have hh := Nat.mul_right_cancel (Nat.gcd_pos_of_pos_left b ha) h
  subst c
  exact ⟨rfl,Nat.mul_left_cancel ha (he.trans (mul_comm _ _)) |>.symm⟩

theorem drop (X : ℕ) (hd : 0<d) :
    (X/(d+1))^2 + X^2/(d+1) ≤ X^2/d := by
  let u := X/(d+1)
  let v := X^2/(d+1)
  have h₁ : u*(d+1) ≤ X := Nat.div_mul_le_self _ _
  have h₂ : v*(d+1) ≤ X^2 := Nat.div_mul_le_self _ _
  have h₃ : u^2*d ≤ v := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<d+1)).mpr
    have hh := Nat.pow_le_pow_left h₁ 2
    have he := Nat.mul_le_mul_left (u^2*(d+1)) (Nat.le_succ d)
    nlinarith only [hh,he]
  change u^2+v ≤ _
  apply (Nat.le_div_iff_mul_le hd).mpr
  nlinarith only [h₂,h₃]

theorem tail (X : ℕ) (hk : 0<K) :
    ∑ d ∈ Ico K X, (X/(d+1))^2 ≤ X^2/K := by
  by_cases h : K ≤ X
  · suffices ∀ j, K≤j → (∑ d ∈ Ico K j, (X/(d+1))^2) + X^2/j ≤ X^2/K from
      (Nat.le_add_right _ _).trans (this X h)
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [sum_Ico_succ_top hj]
      have := drop X (hk.trans_le hj)
      omega
  · simp [Ico_eq_empty_of_le (le_of_not_ge h)]

def multiples (X d : ℕ) := (Icc 1 (X/d)).image (d*·)

theorem multiple (ha : a ∈ Icc 1 X) (hd : d ∣ a) : a ∈ multiples X d := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
  have h := Nat.pos_of_dvd_of_pos hd h₁
  obtain ⟨j,rfl⟩ := hd
  exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h₁,
    (Nat.le_div_iff_mul_le h).mpr (by rwa [mul_comm])⟩,rfl⟩

def thick (X K : ℕ) :=
  (Ico K X).biUnion fun d => multiples X (d+1) ×ˢ multiples X (d+1)

theorem thick_bound (X : ℕ) (hk : 0<K) : (thick X K).card ≤ X^2/K := by
  apply card_biUnion_le.trans
  apply le_trans _ (tail X hk)
  apply sum_le_sum
  intro d _
  have h : (multiples X (d+1)).card ≤ X/(d+1) := by
    apply card_image_le.trans
    simp [Nat.card_Icc]
  rw [card_product,sq]
  exact Nat.mul_le_mul h h

theorem thick_mem (ha : a ∈ Icc 1 X) (hb : b ∈ Icc 1 X)
    (hh : K<a.gcd b) : (a,b) ∈ thick X K := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
  have hl := (Nat.gcd_le_left b h₁).trans h₂
  refine mem_biUnion.mpr ⟨a.gcd b-1,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact mem_product.mpr ⟨multiple ha (Nat.gcd_dvd_left _ _),multiple hb (Nat.gcd_dvd_right _ _)⟩

end BitRace.PlusTrace.Solo

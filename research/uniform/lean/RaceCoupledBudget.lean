import RaceCoupledRoots

/-! 冻结期望时钟给出的廉价成功质量以及受限的写回费用。 -/
namespace BitRace.Coupled
variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
theorem cheap (s : Finset ι) (w : ι → ℚ) (g : ι → ℕ) (ok : ι → Bool) (U a : ℕ)
    (pos : ∀ i ∈ s, 0 ≤ w i) (norm : ∑ i ∈ s, w i = 1)
    (base : ∀ i ∈ s, a ≤ g i) (ha : 1 ≤ a)
    (pay : ∑ i ∈ s, w i * g i < U * ∑ i ∈ s with ok i, w i) :
    (1:ℚ) < (U+1-a) * ∑ i ∈ s with ok i ∧ g i ≤ U, w i := by
  have h : ∑ i ∈ s, w i * a + (U+1-a : ℚ) * ∑ i ∈ s with ok i, w i ≤
      ∑ i ∈ s, w i * g i + (U+1-a : ℚ) * ∑ i ∈ s with ok i ∧ g i ≤ U, w i := by
    simp only [Finset.sum_filter,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have h₁ : (a:ℚ) ≤ g i := by exact_mod_cast base i hi
    have h₂ := pos i hi
    by_cases e : ok i=true
    · by_cases c : g i ≤ U
      · simp [e,c,mul_le_mul_of_nonneg_left h₁ h₂]
      have h₃ : (U:ℚ)+1 ≤ g i := by exact_mod_cast Nat.lt_of_not_ge c
      simp only [e,c,and_false,ite_false,ite_true,mul_zero]
      nlinarith
    · simp [e,mul_le_mul_of_nonneg_left h₁ h₂]
  rw [←Finset.sum_mul,norm,one_mul] at h
  have mass : ∑ i ∈ s with ok i, w i ≤ 1 := norm ▸
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => pos i hi)
  have h₁ : (1:ℚ) ≤ a := by exact_mod_cast ha
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr mass)]

theorem uniform (s : Finset ι) (g : ι → ℕ) (ok : ι → Bool) (U a : ℕ)
    (base : ∀ i ∈ s, a ≤ g i) (ha : 1 ≤ a)
    (pay : ∑ i ∈ s, g i < U * (s.filter fun i => ok i).card) :
    s.card < (U+1-a) * (s.filter fun i => ok i ∧ g i ≤ U).card := by
  let A := s.filter fun i => ok i
  let C := s.filter fun i => ok i ∧ g i ≤ U
  have sub : C ⊆ A := fun i hi => by simp only [C,A,Finset.mem_filter] at *; tauto
  have h : a*s.card + (U+1-a)*(A \ C).card ≤ ∑ i ∈ s, g i := by
    rw [mul_comm a,←Finset.sum_const_nat (s:=s) (f:=fun _ => a) (fun _ _ => rfl),
      mul_comm (U+1-a),←Finset.sum_const_nat (s:=A \ C) (f:=fun _ => U+1-a) (fun _ _ => rfl)]
    have eq : A \ C = s.filter fun i => ok i ∧ U < g i := by
      ext i;simp [A,C];tauto
    rw [eq,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have := base i hi
    split <;> omega
  rw [Finset.card_sdiff_of_subset sub] at h
  have h₀ := Finset.card_le_card sub
  have h₁ : A.card ≤ s.card := Finset.card_filter_le ..
  change _ < U*A.card at pay
  have p := Nat.mul_le_mul_left (a-1) h₁
  have q := Nat.mul_le_mul_right A.card (show U ≤ U+1-a+(a-1) by omega)
  rw [add_mul] at q
  rw [Nat.mul_sub] at h
  rw [Nat.sub_mul (a) 1 s.card,one_mul] at p
  have t := Nat.mul_le_mul_left (U+1-a) h₀
  have r := Nat.mul_le_mul_right s.card ha
  rw [one_mul] at r
  change _ < _ * C.card
  omega

theorem layers {b c d : ℕ} (bc : 2*c ≤ b) (hb : 1 ≤ b)
    (paid : (2*b-c)*d ≤ CM.U b + CM.V b) : 3*d ≤ 2*b+48+2*c := by
  have bound := CM.U_upper b
  have cmp := CM.V_le_U b
  have p : 3*(2*b-c)*d ≤ 4*b^2+48*b := by nlinarith
  have safe : (2*b-c)*(2*b+48+2*c) ≥ 4*b^2+48*b := by
    have e : 2*b-c+c=2*b := by omega
    nlinarith [Nat.mul_le_mul_right c bc,Nat.mul_le_mul_right 48 bc]
  exact Nat.le_of_mul_le_mul_left (by nlinarith only [safe,p]) (by omega : 0<2*b-c)

theorem barrier {K : Type} [Field K] [DecidableEq K] (s : Finset K)
    (g : K → ℕ) (ok : K → Bool) {b c d r t : ℕ}
    (bits : s.card = 2^b) (base : ∀ i ∈ s, 1 ≤ g i)
    (pay : ∑ i ∈ s, g i < CM.U b * (s.filter fun i => ok i).card)
    (bc : 2*c ≤ b) (hb : 1 ≤ b)
    (paid : (2*b-c)*d ≤ CM.U b + CM.V b)
    (path : Spine K (2^d) t r (s.filter fun i => ok i ∧ g i ≤ CM.U b)) :
    3*d ≤ 2*b+48+2*c ∧ 2^b < CM.U b*(2^r*((t+1)*2^d)) := by
  have z := uniform s g ok (CM.U b) 1 base le_rfl pay
  rw [bits,Nat.add_sub_cancel] at z
  exact ⟨layers bc hb paid,z.trans_le (Nat.mul_le_mul_left _ (count path))⟩

end BitRace.Coupled

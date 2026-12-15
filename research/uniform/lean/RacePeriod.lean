import RaceSplit

/-! 局部扭转矩形、分母互素的投影选择及参数余量。 -/
namespace BitRace.Period

theorem rectangle {A B e T : ℕ} (large : e < (A+1)*(B+1))
    (dir : Fin (A+1) × Fin (B+1) → Fin e)
    (weight : Fin (A+1) × Fin (B+1) → ℕ)
    (inj : Function.Injective weight) (bound : ∀ i, weight i < T) :
    ∃ i j, dir i = dir j ∧ weight i ≠ weight j ∧
      weight i < T ∧ weight j < T := by
  obtain ⟨i,j,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt dir
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using large)
  exact ⟨i,j,h,fun t => ne (inj t),bound i,bound j⟩

theorem projected {t z D : ℕ} (prime : t.Prime) (ht : ¬t ∣ z)
    (dvd : D ∣ t*z) (pos : 0<D) :
    D / Nat.gcd D t = D ∨ D / Nat.gcd D z = t := by
  by_cases h : t ∣ D
  · obtain ⟨u,hu⟩ := h
    rw [hu] at dvd ⊢
    have hz := Nat.dvd_of_mul_dvd_mul_left prime.pos dvd
    obtain ⟨v,hv⟩ := hz
    have g : Nat.Coprime t v := prime.coprime_iff_not_dvd.mpr
      (fun H => ht (hv.symm ▸ dvd_mul_of_dvd_right H u))
    have pu : 0<u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu; omega)
    right
    rw [hv,mul_comm t u,Nat.gcd_mul_left,g.gcd_eq_one,mul_one,Nat.mul_div_cancel_left _ pu]
  · left
    rw [(prime.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one,Nat.div_one]

variable {F : Type*} [Field F]

theorem rotate (x z : F) (N : ℕ)
    (hz : z^N = z) (hx : x^N = z*x)
    (allTwists : ∀ j : ℕ, (z^j*x-1)^N = z^(j+1)*x-1) (i j : ℕ) :
    (z^j*x-1)^(N^i) = z^(j+i)*x-1 ∧ x^(N^i)=z^i*x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ N,pow_mul,pow_mul,ih.1,ih.2,allTwists,mul_pow,←pow_mul,mul_comm i,
        pow_mul,hz,hx,pow_succ z i]
    exact ⟨by rw [Nat.add_assoc],by rw [mul_assoc]⟩

theorem geometry (z : F) (e : ℕ) (h : z^e = 1) (ne : z ≠ 1) :
    (∑ i ∈ Finset.range e, z^i) = 0 := by
  have a := geom_sum_mul z e
  rw [h,sub_self] at a
  exact (mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr ne)

theorem room :
    (69:ℚ)/100 < 70/100 ∧ 70/100 < (143:ℚ)/200 ∧
    1+2*(21:ℚ)/100 < 143/100 ∧ 2*(143:ℚ)/100 < 288/100 ∧
    (1-(21:ℚ)/100)/2 < 398/1000 ∧ (398:ℚ)/1000 < (80:ℚ)/200 ∧
    (398:ℚ)/1000+1/2 < 90/100 ∧ (288:ℚ)/100+90/100 < 38/10 ∧
    (143:ℚ)/100+74/100+90/100 < 38/10 ∧
    1+3*(74:ℚ)/100 < 38/10 ∧ 2+74/100+(90:ℚ)/100 < 38/10 := by
  norm_num

open Polynomial in
theorem exclude {A B e T : ℕ} {K W : Type} [Field K] [Fintype W]
    (large : e < (A+1)*(B+1)) (dir : Fin (A+1) × Fin (B+1) → Fin e)
    (weight : Fin (A+1) × Fin (B+1) → ℕ)
    (inj : Function.Injective weight) (bound : ∀ i, weight i < T)
    (f : W → K) (many : T ≤ Fintype.card W) (sep : Function.Injective f)
    (act : ∀ i j, dir i = dir j → ∀ w, f w ^ weight i = f w ^ weight j) : False := by
  obtain ⟨i,j,h,ne,hi,hj⟩ := rectangle large dir weight inj bound
  have hz : (X:K[X])^weight i-X^weight j = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ sep
    · intro w
      rw [eval_sub,eval_pow,eval_pow,eval_X,act i j h,sub_self]
    exact lt_of_le_of_lt (natDegree_sub_le ..) (by rw [natDegree_X_pow,natDegree_X_pow]; omega)
  have he := congrArg natDegree (sub_eq_zero.mp hz)
  rw [natDegree_X_pow,natDegree_X_pow] at he
  exact ne he

#print axioms exclude
#print axioms rectangle
#print axioms projected
#print axioms rotate
#print axioms geometry
#print axioms room
end BitRace.Period

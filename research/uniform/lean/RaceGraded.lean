import RacePeriod

/-! 分档方案的局部必要条件。矩形两边均有正代价，不能用点数替代根数预算。 -/
namespace BitRace.Graded

/-- 容量至多 2^(2e) 时，从矩形加权边长预算推出次数下界。 -/
theorem width {A B e C D : ℕ} (hc : 2 ≤ C) (hd : 2 ≤ D)
    (large : e < (A+1)*(B+1)) (cost : C*A + D*B < 2*e) :
    C*D < 4*e := by
  have ha : 1 ≤ A := by
    by_contra! h
    have hz : A = 0 := by omega
    rw [hz, zero_add, one_mul] at large
    have := Nat.mul_le_mul_right B hd
    omega
  have hb : 1 ≤ B := by
    by_contra! h
    have hz : B = 0 := by omega
    rw [hz, zero_add, mul_one] at large
    have := Nat.mul_le_mul_right A hc
    omega
  have box : e < 4*(A*B) := by
    calc
      e < (A+1)*(B+1) := large
      _ ≤ (2*A)*(2*B) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have sq := Nat.mul_self_lt_mul_self_iff.mpr cost
  have mid : C*D*(A*B) < e*e := by
    nlinarith [sq, sq_nonneg ((C*A:ℤ) - (D*B:ℤ))]
  apply Nat.lt_of_mul_lt_mul_right (a := e)
  calc
    C*D*e ≤ C*D*(4*(A*B)) := Nat.mul_le_mul_left _ box.le
    _ = 4*(C*D*(A*B)) := by ring
    _ < 4*(e*e) := Nat.mul_lt_mul_of_pos_left mid (by decide)
    _ = _ := by ring

/-- 两个子域中至少一个保阶过门槛。h 是被商掉的子群阶。 -/
theorem chooseProjection {t z d L : ℕ} (prime : t.Prime) (ht : ¬t ∣ z)
    (dvd : d ∣ t*z) (pos : 0 < d) (dl : L ≤ d) (tl : L ≤ t) :
    L ≤ d / Nat.gcd d t ∨ L ≤ d / Nat.gcd d z := by
  rcases BitRace.Period.projected prime ht dvd pos with h | h
  · exact Or.inl (h.symm ▸ dl)
  · exact Or.inr (h.symm ▸ tl)

/-- 所有档的联合失败不需要假设档间独立。 -/
theorem badUnion {α : Type} [DecidableEq α] (s : Finset ℕ) (bad : ℕ → Finset α)
    (a cap : ℕ) (size : ∀ i ∈ s, (bad i).card ≤ a)
    (small : s.card * a < cap) : (s.biUnion bad).card < cap := by
  refine lt_of_le_of_lt Finset.card_biUnion_le ?_
  exact lt_of_le_of_lt (Finset.sum_le_card_nsmul s _ a size) (by simpa using small)

/-- 原族位长上界与 CM 上界一旦给出，第 41 轮的这一项冷读独自越线。 -/
theorem coldBudget {j b U : ℕ} (hb : b ≤ 12*j+1)
    (hu : 3*U ≤ 2*b^2+24*b) :
    U < (2*j+2)*(4+6*(4*j+1)+18*(4*j+1)) := by
  nlinarith [Nat.pow_le_pow_left hb 2]

#print axioms width
#print axioms chooseProjection
#print axioms badUnion
#print axioms coldBudget
end BitRace.Graded

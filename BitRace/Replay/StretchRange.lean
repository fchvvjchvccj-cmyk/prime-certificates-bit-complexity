import BitRace.Replay.StretchColumns

/-! Batch arithmetic domain for any generated factors, including composites.
The estimate is strict in both directions of the final congruence test. -/
namespace BitRace.PowerClass.Stretch.Nineteen

variable {K J n : ℕ}

theorem product_bound (f g : Vector) (hf : ∀ i, f i ≤ n) (hg : ∀ i, g i ≤ n)
    (i : Slot) : cyclic f g i ≤ 19*n^2 := by
  unfold cyclic
  calc
    _ ≤ ∑ _j : Slot, n*n := Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hf j) (hg (i-j))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul,pow_two]

theorem capacity (big : 152 < 2^K) (pos : 0 < n) (fit : n < (2^K)^J)
    (f g : Vector) (hf : ∀ i, f i ≤ n) (hg : ∀ i, g i ≤ n)
    (i j : Slot) :
    f i < (2^K)^(J+1) ∧
    cyclic f g i < (2^K)^(J+(J+2)) ∧
    cyclic f g i + n ≤ (2^K)^(J+(J+2)) ∧
    n < (2^K)^(J+(J+2)) ∧
    cyclic f g i < cyclic f g j + (2^K)^(J+(J+2)-(J+1))*n := by
  have B : 1 ≤ 2^K := by omega
  have first : n < (2^K)^(J+1) :=
    fit.trans_le (Nat.pow_le_pow_right B (by omega))
  have gap : cyclic f g i + n ≤ (2^K)^(J+1)*n := by
    have cap := product_bound f g hf hg i
    have sq : n ≤ n^2 := by simpa only [pow_two,Nat.one_mul] using Nat.mul_le_mul_right n pos
    calc
      _ ≤ 20*n^2 := by omega
      _ = 20*n*n := by ring
      _ ≤ 2^K*(2^K)^J*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) fit.le)
      _ = _ := by rw [pow_succ']
  have enough : (2^K)^(J+1) * n ≤ (2^K)^(J+(J+2)) := by
    rw [show J+(J+2) = (J+1)+(J+1) by omega,pow_add _ (J+1) (J+1)]
    exact Nat.mul_le_mul_left _ first.le
  have nc : n < (2^K)^(J+(J+2)) := fit.trans_le (Nat.pow_le_pow_right B (by omega))
  rw [show J+(J+2)-(J+1)=J+1 by omega]
  exact ⟨(hf i).trans_lt first,by omega,gap.trans enough,nc,by omega⟩

end BitRace.PowerClass.Stretch.Nineteen

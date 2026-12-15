import Mathlib

/-! 负一检查和逐素因子满阶检查。定理对所有整数代表、非平方自由模数同样适用。 -/
namespace BitRace.Force
variable {n p R s : ℕ}

theorem exact_order (hp : p.Prime) (x : ZMod p) (pos : 0 < R)
    (h : x^R=1) (low : ∀ r : ℕ, r.Prime → r ∣ R → x^(R/r) ≠ 1) : R ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have ne : x ≠ 0 := by
    intro a
    rw [a,zero_pow pos.ne'] at h
    exact zero_ne_one h
  rw [← orderOf_eq_of_pow_and_pow_div_prime h low]
  exact ZMod.orderOf_dvd_card_sub_one ne

theorem dyadic (hp : p.Prime) (odd : 2 < p) (x : ZMod p)
    (h : x^(2^s) = -1) : 2^(s+1) ∣ p-1 := by
  let : Fact (2 < p) := ⟨odd⟩
  apply exact_order hp x (by positivity)
  · rw [pow_succ,pow_mul,h];ring
  intro r hr dv
  have he := (Nat.dvd_prime Nat.prime_two).mp (hr.dvd_of_dvd_pow dv)
  rw [he.resolve_left hr.ne_one,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2),h]
  exact ZMod.neg_one_ne_one

theorem forced (ho : Odd n) (hp : p.Prime) (dv : p ∣ n) (x : ℕ)
    (h : x^(2^s)+1 ≡ 0 [MOD n]) : 2^(s+1) ∣ p-1 := by
  have odd := Nat.odd_iff.mp (Nat.coprime_two_left.mp
    ((Nat.coprime_two_left.mpr ho).of_dvd_right dv))
  have := hp.two_le
  have a := h.of_dvd dv
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_zero] at a
  exact dyadic hp (by omega) (x : ZMod p) (eq_neg_of_add_eq_zero_left a)

theorem impossible (ho : Odd n) (hp : p.Prime) (dv : p ∣ n)
    (shape : p ≡ 1+2^s [MOD 2^(s+1)]) (x : ℕ) :
    ¬ x^(2^s)+1 ≡ 0 [MOD n] := by
  intro h
  have a := forced ho hp dv x h
  have b := (Nat.modEq_iff_dvd' hp.one_le).mpr a
  have c : 0 ≡ 2^s [MOD 2^(s+1)] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) (by rw [add_zero];exact b.trans shape)
  exact (show ¬ s+1 ≤ s by omega)
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (Nat.modEq_zero_iff_dvd.mp c.symm))

def Strict (n R w : ℕ) : Prop :=
  w^R ≡ 1 [MOD n] ∧ ∀ r : ℕ, r.Prime → r ∣ R → Nat.Coprime (w^(R/r)+n-1) n

theorem all_factors {w : ℕ} (npos : 1 ≤ n) (pos : 0 < R) (h : Strict n R w)
    (hp : p.Prime) (dv : p ∣ n) : R ∣ p-1 := by
  apply exact_order hp (w : ZMod p) pos
  · simpa only [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] using h.1.of_dvd dv
  intro r hr dr bad
  have e : 1 ≡ w^(R/r)+n [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,bad,
      (ZMod.natCast_eq_zero_iff _ _).mpr dv,add_zero]
  exact (hp.coprime_iff_not_dvd.mp ((h.2 r hr dr).of_dvd_right dv).symm)
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ w^(R/r)+n)).mp e)

end BitRace.Force

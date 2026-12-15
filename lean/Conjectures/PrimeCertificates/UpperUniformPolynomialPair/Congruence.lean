import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Grid

namespace UniformPair

open Polynomial Finset

/-- 对每个小模数检查循环多项式同余。 -/
def Congruence (n r a : ℕ) : Prop :=
  (X ^ r - 1 : Polynomial (ZMod n)) ∣
    (X - C (a : ZMod n)) ^ n - (X ^ n - C (a : ZMod n))

theorem prime_congruence {n : ℕ} (hn : n.Prime) (r a : ℕ) : Congruence n r a := by
  let : Fact n.Prime := ⟨hn⟩
  unfold Congruence
  rw [sub_pow_char, ← map_pow, ZMod.pow_card, sub_self]
  exact dvd_zero _

variable {F : Type} [Field F] {n p r a : ℕ}

/-- 在特征为素因子 p 的域内，指数 m 对每个 r 次单位根都与平移相容。 -/
def Good (F : Type) [Field F] (r a m : ℕ) : Prop :=
  ∀ z : F, z ^ r = 1 → (z - a) ^ m = z ^ m - a

theorem reduced [CharP F p] (hd : p ∣ n) (hc : Congruence n r a) :
    Good F r a n := by
  intro z hz
  let φ := eval₂RingHom (ZMod.castHom hd F) z
  have hX : φ X = z := by simp [φ]
  have hC : φ (C (a : ZMod n)) = (a : F) := by simp [φ]
  have hh := map_dvd φ hc
  rw [map_sub, map_pow, hX, hz, map_one, sub_self, zero_dvd_iff,
      map_sub, map_pow, map_sub, hX, hC, map_sub, map_pow, hX, hC, sub_eq_zero] at hh
  exact hh

theorem good_prime [Fact p.Prime] [CharP F p] : Good F r a p := by
  intro z _
  have h : (a : F) ^ p = a := map_natCast (frobenius F p) a
  rw [sub_pow_char, h]

theorem Good.mul {i j : ℕ} (hi : Good F r a i) (hj : Good F r a j) :
    Good F r a (i*j) := by
  intro z hz
  rw [pow_mul, hi z hz, pow_mul]
  exact hj _ (by rw [pow_right_comm, hz, one_pow])

theorem Good.pow {i : ℕ} (h : Good F r a i) (j : ℕ) : Good F r a (i^j) := by
  induction j with
  | zero => intro z _; simp
  | succ j ih => rw [pow_succ]; exact ih.mul h

theorem grid_good [Fact p.Prime] [CharP F p] (hd : p ∣ n) (hc : Congruence n r a)
    {k : ℕ} (x : Grid k) : Good F r a (exponent n p x) :=
  ((reduced hd hc).pow x.1.val).mul (good_prime.pow x.2.val)

noncomputable def factors (F : Type) [Field F] (s : Finset ℕ) : Polynomial F :=
  ∏ a ∈ s, (X - C (a : F))

theorem factors_degree (s : Finset ℕ) : (factors F s).natDegree ≤ s.card := by
  apply (natDegree_prod_le s _).trans
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, le_refl]

theorem factors_eval {s : Finset ℕ} {z : F} (hz : z ^ r = 1) {m : ℕ}
    (h : ∀ a ∈ s, Good F r a m) :
    (factors F s).eval (z ^ m) = ((factors F s).eval z) ^ m := by
  simp only [factors, eval_prod, eval_sub, eval_X, eval_C, ← prod_pow]
  exact prod_congr rfl (fun i hi => (h i hi z hz).symm)

theorem factors_root [CharP F p] {s : Finset ℕ} (ha : a < p)
    (hs : ∀ i ∈ s, i < p) : (factors F s).eval (a : F) = 0 ↔ a ∈ s := by
  simp only [factors, eval_prod, eval_sub, eval_X, eval_C, prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨i, hi, eq⟩
    exact (CharP.natCast_injOn_Iio F p ha (hs i hi) eq).symm ▸ hi
  · exact fun h => ⟨a, h, rfl⟩

theorem primitive_eq {z : F} (hr : 0 < r) (hz : IsPrimitiveRoot z r) {i j : ℕ} :
    z ^ i = z ^ j ↔ i ≡ j [MOD r] := by
  rw [← pow_mod_orderOf z i, ← pow_mod_orderOf z j, ← hz.eq_orderOf]
  have pos := hr
  exact ⟨hz.pow_inj (Nat.mod_lt _ pos) (Nat.mod_lt _ pos), fun h => congrArg (z ^ ·) h⟩

noncomputable def value (z : F) (s : Finset ℕ) := (factors F s).eval z

end UniformPair

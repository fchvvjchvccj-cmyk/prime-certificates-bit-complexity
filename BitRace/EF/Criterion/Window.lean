import Mathlib

/-!
剩余类中除数的短证书。用泰勒系数模 n 的递降幂写出格的同余条件。
这里只用抽屉原理证明有短多项式，不假定格约化免费，也不用浮点数判断。
-/

namespace BitRace.EF.Criterion.Window

open Polynomial Finset

/-- 每个系数分别限长，允许不等宽的盒子。 -/
abbrev Box {L : ℕ} (w : Fin L → ℕ) := (j : Fin L) → Fin (2 ^ w j)

variable {L n t u d x : ℕ} {w : Fin L → ℕ}

/-- 用两个自然系数向量的差表示有符号多项式。 -/
noncomputable def form (a : Box w) : ℤ[X] :=
  ∑ j : Fin L, C ((a j).val : ℤ) * X ^ j.val

theorem coeff_form (a : Box w) (j : Fin L) : (form a).coeff j.val = (a j).val := by
  rw [form, finsetSum_coeff, sum_eq_single j]
  · simp [coeff_X_pow]
  · intro k _ h
    have hv : j.val ≠ k.val := fun he => h (Fin.ext he.symm)
    simp [coeff_X_pow, hv]
  · simp

theorem form_injective : Function.Injective (form (w := w)) := by
  intro a b he
  funext j
  apply Fin.ext
  have h := congrArg (fun P : ℤ[X] => P.coeff j.val) he
  simpa only [coeff_form, Int.natCast_inj] using h

theorem degree_form (a : Box w) : (form a).natDegree ≤ L - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem form_value (a : Box w) (x : ℕ) :
    (form a).eval (x : ℤ) = ((∑ j : Fin L, (a j).val * x ^ j.val : ℕ) : ℤ) := by
  simp [form, eval_finsetSum]

/-- 这是可直接检查的整除条件。复核时不必相信生成短向量的算法。 -/
def Aligned (n u t : ℕ) (P : ℤ[X]) : Prop :=
  ∀ j < t, (n : ℤ) ^ (t - j) ∣ (taylor (u : ℤ) P).coeff j

private noncomputable def key (n u t : ℕ) (a : Box w) (j : Fin t) : ZMod (n ^ (t - j.val)) :=
  ((taylor (u : ℤ) (form a)).coeff j.val : ℤ)

theorem box_collision (hn : 0 < n) (u t : ℕ)
    (hsize : n ^ (∑ j : Fin t, (t - j.val)) < 2 ^ (∑ j : Fin L, w j)) :
    ∃ a b : Box w, a ≠ b ∧ Aligned n u t (form a - form b) := by
  have : NeZero n := ⟨hn.ne'⟩
  have h : Fintype.card ((j : Fin t) → ZMod (n ^ (t - j.val))) < Fintype.card (Box w) := by
    unfold Box
    simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin, prod_pow_eq_pow_sum]
    exact hsize
  obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (key n u t) h
  refine ⟨a, b, hne, ?_⟩
  intro j hj
  rw [map_sub, coeff_sub, ← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact congrFun he.symm ⟨j, hj⟩

/-- 若 d 整除 n，且 x 与中心 u 模 d 相同，则 d^t 整除 P(x)。 -/
theorem eval_dvd {P : ℤ[X]} (ha : Aligned n u t P) (hd : d ∣ n)
    (hx : (d : ℤ) ∣ (x : ℤ) - u) : (d : ℤ) ^ t ∣ P.eval (x : ℤ) := by
  have h : P.eval (x : ℤ) = (taylor (u : ℤ) P).eval ((x : ℤ) - u) := by
    rw [taylor_eval, sub_add_cancel]
  rw [h, eval_eq_sum_range]
  refine Finset.dvd_sum ?_
  intro j _
  by_cases hj : j < t
  · have hc := (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hd) (t - j)).trans (ha j hj)
    have hz := mul_dvd_mul hc (pow_dvd_pow_of_dvd hx j)
    rwa [← pow_add, Nat.sub_add_cancel hj.le] at hz
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (le_of_not_gt hj)).trans
      (pow_dvd_pow_of_dvd hx _)) _

/-- 中心 u 直接使用 n−1 的商，不求模逆。 -/
theorem quotient_center {F : ℕ} (hn : n = F * u + 1) (he : d = F * x + 1)
    (hd : d ∣ n) : (d : ℤ) ∣ (x : ℤ) - u := by
  have h₁ : (d : ℤ) ∣ (n : ℤ) * x :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _
  have heq : (x : ℤ) - u = n * (x : ℤ) - d * (u : ℤ) := by
    rw [hn, he]
    push_cast
    ring
  rw [heq]
  exact dvd_sub h₁ (dvd_mul_right _ _)

/-- 两个小于 d^t 的非负数若相差 d^t 的倍数，就必须相等。 -/
theorem root_of_bounds {a b : Box w} (ha : Aligned n u t (form a - form b)) (hd : d ∣ n)
    (hx : (d : ℤ) ∣ (x : ℤ) - u)
    (h : ∀ c : Box w, (∑ j : Fin L, (c j).val * x ^ j.val) < d ^ t) :
    (form a - form b).eval (x : ℤ) = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (eval_dvd ha hd hx)
  rw [eval_sub, form_value, form_value, ← Int.natCast_pow, Int.natAbs_natCast]
  have := h a
  have := h b
  omega

end BitRace.EF.Criterion.Window

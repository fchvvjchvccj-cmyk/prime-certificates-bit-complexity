import RecoverGrid

/-! 未知缺失倍数只进入高度界，不进入格基。 -/
namespace BitRace.Recover
open Finset

theorem partialCapture {C M H t l L U a b d : ℕ} {z : ℤ} {c A : ℕ → ℤ}
    (dv : H*t+1 ∣ C) (lp : l ≠ 0) (dm : t ∣ l*M) (inv : (C:ℤ) ∣ H*z+1)
    (lo : L ≤ t) (hi : t ≤ U)
    (shift : (∑ i ∈ range (d+1), c i*(t:ℤ)^i) =
      ∑ i ∈ range (d+1), A i*((t:ℤ)-z)^i)
    (ac : ∀ i ≤ d, (C:ℤ)^(a-i) ∣ A i)
    (bc : ∀ i ≤ d, (M:ℤ)^(b-i) ∣ c i)
    (height : (l:ℤ)^b * (∑ i ∈ range (d+1), |c i| * (U:ℤ)^i) < (H:ℤ)^a*L^(a+b)) :
    (∑ i ∈ range (d+1), c i*(t:ℤ)^i) = 0 := by
  let w := ∑ i ∈ range (d+1), c i*(t:ℤ)^i
  have cp : IsCoprime ((H*t+1:ℕ):ℤ) (t:ℤ) := by
    refine ⟨1,-(H:ℤ),?_⟩
    push_cast
    ring
  have ha : ((H*t+1:ℕ):ℤ)^a ∣ w := by
    unfold w
    rw [shift]
    exact localPower dv (center dv inv) ac
  have hb : (t:ℤ)^b ∣ (l:ℤ)^b*w := by
    unfold w
    rw [mul_sum]
    apply dvd_sum
    intro i hi
    have m := bc i (Nat.le_of_lt_succ (mem_range.mp hi))
    have sm : (t:ℤ)^(b-i) ∣ (l:ℤ)^b*c i := by
      have dd : (t:ℤ) ∣ (l:ℤ)*M := by exact_mod_cast dm
      have v := pow_dvd_pow_of_dvd dd (b-i)
      rw [mul_pow] at v
      exact dvd_trans v (mul_dvd_mul (pow_dvd_pow _ (by omega)) m)
    rw [← mul_assoc]
    refine dvd_trans ?_ (mul_dvd_mul sm (dvd_refl _))
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  have both := cp.pow.mul_dvd (dvd_mul_of_dvd_right ha ((l:ℤ)^b)) hb
  have wt : |(l:ℤ)^b*w| < ((H*t+1:ℕ):ℤ)^a*(t:ℤ)^b := by
    refine lt_of_le_of_lt ?_ (height.trans_le ?_)
    · rw [abs_mul,abs_pow,Int.abs_natCast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold w
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      simp only [abs_mul,abs_pow,Int.abs_natCast]
      gcongr
    · rw [pow_add,← mul_assoc,← mul_pow]
      push_cast
      have ht : (H:ℤ)*L ≤ (H:ℤ)*t+1 := by
        exact le_trans (by gcongr : (H:ℤ)*L ≤ (H:ℤ)*t) (by omega)
      gcongr
  by_contra ne
  have v : ((H*t+1:ℕ):ℤ)^a*(t:ℤ)^b ∣ |(l:ℤ)^b*w| := by
    rcases le_total 0 ((l:ℤ)^b*w) with l|l
    · rwa [abs_of_nonneg l]
    rwa [abs_of_nonpos l,dvd_neg]
  exact (not_lt_of_ge (Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast lp)) ne)) v)) wt


theorem plainSquare (x g : ℚ) :
    8*((x+g)^2+x^2-x)=(4*x+2*g-1)^2+(4*g^2+4*g-1) := by ring

theorem sliceSquare (x g : ℚ) :
    4*(2-g)*((1-g)*(x+g)^2+x^2-(1-g)*x)=
      (2*(2-g)*x-(1-g)*(1-2*g))^2+(1-g)*(5*g-1) := by ring

theorem bestLoss (g u v : ℚ) :
    4*(2-g)*(2*(1/2-v)*g-(1/2-v)^2-(1-g)*v^2-2*u*v) =
      5*g-1-4*u*(1-2*g)+4*u^2-(2*(2-g)*v-(1-2*g-2*u))^2 := by ring

theorem lowMass (u : ℚ) (h : u < 1/18) :
    0 < 2*(3/8:ℚ)*(2/9)-(3/8:ℚ)^2-(1-2/9)*(1/8:ℚ)^2-2*u*(1/8) := by
  linarith

end BitRace.Recover

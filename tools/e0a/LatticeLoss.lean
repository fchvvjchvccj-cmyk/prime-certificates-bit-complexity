import LatticeAffine

/-! 用整位损失给交换轮及其全部商记账，避免累加浮点近似。 -/
namespace BitRace.LatticeEnd

theorem swapLoss {A B : ℚ} {e : ℕ} (a : 0 < A) (b : 0 < B)
    (fail : 4*B < 3*A) (least : 2^e*B ≤ 2*A) :
    2^e * B^4 ≤ A^4 := by
  calc
    _ = (2^e*B)*B^3 := by ring
    _ ≤ 2*A*(3*A/4)^3 := by gcongr; linarith
    _ ≤ A^4 := by nlinarith only [show 0 ≤ A^4 by positivity]

theorem lossSum (p : ℕ → ℚ) (e : ℕ → ℕ) (m : ℕ)
    (step : ∀ i < m, 2^(e i) * p (i+1)^4 ≤ p i ^4) :
    2^(∑ i ∈ Finset.range m, e i) * p m ^4 ≤ p 0 ^4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,pow_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (step m (by omega)) (by positivity)).trans
      (ih (fun i h => step i (by omega)))

theorem swapSize {x y u t v : ℚ} (ht : 0 < t) (hv : v = u^2+t)
    (small : v < 3/4) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) (hu : |u| ≤ 1/2) :
    |u/v| ≤ 1/v ∧ |(x*u+y*t)/v| ≤ 1/v ∧ |x-u*y| ≤ 1/v := by
  have vp : 0 < v := by nlinarith
  have f : |x*u| ≤ 1/2*(1/2) := by rw [abs_mul]; gcongr
  have g : |y*t| ≤ 1/2*1 := by rw [abs_mul,abs_of_pos ht]; gcongr; nlinarith
  have h : |u*y| ≤ 1/2*(1/2) := by rw [abs_mul]; gcongr
  have o : 1 ≤ 1/v := (le_div_iff₀ vp).mpr (by linarith)
  rw [abs_div,abs_div,abs_of_pos vp]
  refine ⟨div_le_div_of_nonneg_right (by linarith) vp.le,
    div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) vp.le,
    (abs_sub _ _).trans (le_trans (by linarith) o)⟩

theorem reduceSize {q x y u L : ℚ} (large : 1 ≤ L) (hx : |x| ≤ L)
    (hy : |y| ≤ L) (hu : |u| ≤ 1/2) (near : |x-q| ≤ 1/2) :
    |q| ≤ 2*L ∧ |y-q*u| ≤ 2*L := by
  have h : |q| ≤ 2*L := by
    rw [abs_le] at hx near ⊢
    constructor <;> linarith
  have h' : |q*u| ≤ 2*L*(1/2) := by rw [abs_mul]; gcongr
  exact ⟨h,(abs_sub _ _).trans (by linarith)⟩

theorem minorStep {A B C q : ℤ} :
    A+q*B+q^2*C = (A+q*B)+q*(q*C) := by ring

end BitRace.LatticeEnd

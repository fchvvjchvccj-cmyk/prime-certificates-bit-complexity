import CubicBatch

/-! 平移区间二阶矩的展开。相关和的数论估计另行给出。 -/
namespace BitRace.Triad
open Finset

theorem energy {P W : ℕ} (f : ℕ → ℕ → ℂ) {T : ℝ}
    (row : ∀ i < W, (∑ j ∈ range W, (∑ x ∈ range P,
      (f x i * star (f x j)).re)) ≤ T) :
    (∑ x ∈ range P, ‖∑ i ∈ range W, f x i‖^2) ≤ W*T := by
  have expand (x : ℕ) : ‖∑ i ∈ range W, f x i‖^2 =
      ∑ i ∈ range W, ∑ j ∈ range W, (f x i * star (f x j)).re := by
    rw [← Complex.normSq_eq_norm_sq]
    have t (z : ℂ) : Complex.normSq z=(z*star z).re := by rw [Complex.star_def,Complex.mul_conj]; simp
    rw [t]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum,Complex.re_sum,Complex.star_def]
    exact sum_comm
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range W, T := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      exact row i (mem_range.mp hi)
    _ = _ := by simp

theorem shortMean {P W h : ℕ} (f : ℕ → ℕ → ℂ) {T : ℝ}
    (row : ∀ i < W, (∑ j ∈ range W, (∑ x ∈ range P,
      (f x i * star (f x j)).re)) ≤ T)
    (size : h ≤ P) (room : 1000*h ≤ W)
    (lip : ∀ i < h, ‖∑ j ∈ range W, f 0 j‖ - 2*i ≤ ‖∑ j ∈ range W, f i j‖)
    (gap : W*T < (h:ℝ)*((W:ℝ)/125)^2) :
    ‖∑ j ∈ range W, f 0 j‖ < (W:ℝ)/100 :=
  energyCut (fun i => ‖∑ j ∈ range W, f i j‖) size lip room
    (lt_of_le_of_lt (energy f row) gap)

end BitRace.Triad

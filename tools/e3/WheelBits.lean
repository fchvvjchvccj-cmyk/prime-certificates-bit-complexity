import tools.e3.ShortRoute

/-! 批量试除只统计明确写出的乘积位数，分组、顺序和重叠均可变。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}

theorem bits (hb : 131072 ≤ b) : 9*b^2 < 10*(primorial (b^2)).size := by
  have hp : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have one : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have log := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have upper (x : ℕ) (hx : 0 < x) : Real.log ↑x ≤ x.size*Real.log 2 := by
    have a := Real.log_le_log (by exact_mod_cast hx : (0:ℝ) < x)
      (by exact_mod_cast (Nat.lt_size_self x).le : (x:ℝ) ≤ 2^x.size)
    rwa [Real.log_pow] at a
  have extra : Real.log ((b:ℝ)^2 + 1) ≤ Real.log 2 + Real.log ((b:ℝ)^2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith
  have c := Chebyshev.theta_ge (b^2)
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast,Nat.cast_pow,
    Real.sqrt_sq hp.le] at c
  have top := c.trans (upper _ (primorial_pos _))
  have logb := upper b (by omega)
  rw [Real.log_pow] at top extra
  norm_num at top extra
  have bound : (b:ℝ)^2 - (1 + 2*b.size) - 4*b*b.size ≤ (primorial (b^2)).size := by
    apply le_of_mul_le_mul_right _ log
    linarith only [top,extra,logb,mul_le_mul_of_nonneg_left logb hp.le]
  have u : (131072:ℝ) ≤ b := by exact_mod_cast hb
  have sm : (64:ℝ)*b.size ≤ b := by exact_mod_cast Density.small hb
  have target : (9:ℝ)*b^2 < 10*(primorial (b^2)).size := by
    nlinarith only [u,sm,bound,mul_le_mul_of_nonneg_left sm hp.le,
      mul_le_mul_of_nonneg_left u hp.le]
  exact_mod_cast target

def Covers (b u : ℕ) : Prop := 0 < u ∧ ∀ q ≤ b^2, Nat.Prime q → q ∣ u

theorem primorial_dvd (cover : Covers b x) : primorial (b^2) ∣ x := by
  apply dvd_trans _ (Nat.prod_primeFactors_dvd _)
  apply Finset.prod_dvd_prod_of_subset
  intro q hq
  obtain ⟨le,hp⟩ := Finset.mem_filter.mp hq
  exact Nat.mem_primeFactors.mpr
    ⟨hp,cover.2 q (Nat.le_of_lt_succ (Finset.mem_range.mp le)) hp,cover.1.ne'⟩

theorem missed (hb : 131072 ≤ b) : b^2 ≤ 2^(b/53) := by
  have hw := Interval.narrow hb
  apply (Nat.pow_le_pow_left (Nat.lt_size_self b).le 2).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end BitRace.Replay.Composite.Early

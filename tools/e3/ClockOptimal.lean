import tools.e3.ClockLaw
namespace BitRace.Replay.Composite.Clock
open Columns Finset

def envelope (d a : ℝ) (j : ℕ) := a-(a-1)*(1+d)^j
noncomputable def factor (d : ℝ) (m : ℕ) := (1+d)^m/((1+d)^m-1)
def constraints (s : ℕ → ℝ) (d a : ℝ) (m : ℕ) :=
  ∀ j ≤ m, d * (∑ i ∈ range j, s i) + 1 - s j ≤ a*j*d

theorem tight (d a : ℝ) (j : ℕ) :
    d * (∑ i ∈ range j, envelope d a i) + 1 - envelope d a j = a*j*d := by
  induction j with
  | zero => simp [envelope]
  | succ j ih =>
    rw [sum_range_succ,Nat.cast_succ]
    unfold envelope at ih ⊢
    rw [pow_succ]
    linarith only [ih]

theorem necessary {d a : ℝ} {m : ℕ} {s : ℕ → ℝ} (hd : 0 < d)
    (h : constraints s d a m) (j : ℕ) (hj : j ≤ m) : envelope d a j ≤ s j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have e : ∑ i ∈ range j, envelope d a i ≤ ∑ i ∈ range j, s i :=
      sum_le_sum fun i hi => ih i (mem_range.mp hi) (by have := mem_range.mp hi;omega)
    linarith only [mul_le_mul_of_nonneg_left e hd.le,h j hj,tight d a j]

theorem optimal {d a : ℝ} {m : ℕ} {s : ℕ → ℝ} (hd : 0 < d) (hm : 0 < m)
    (h : constraints s d a m) (stop : s m=0) : factor d m ≤ a := by
  have g := necessary hd h m le_rfl
  rw [stop,envelope] at g
  have p : 1 < (1+d)^m := one_lt_pow₀ (by linarith) hm.ne'
  exact (div_le_iff₀ (by linarith : 0 < (1+d)^m-1)).mpr (by linarith)

theorem feasible {d : ℝ} {m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    let a := factor d m
    let s := envelope d a
    s 0=1 ∧ s m=0 ∧ Antitone s ∧ constraints s d a m := by
  have p : 1 < (1+d)^m := one_lt_pow₀ (by linarith) hm.ne'
  have u : 1 < factor d m := (lt_div_iff₀ (by linarith : 0 < (1+d)^m-1)).mpr (by linarith)
  refine ⟨by simp [envelope],?_,?_,fun j _ => (tight _ _ j).le⟩
  · dsimp [envelope,factor]
    field_simp
    ring
  · intro i j e
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+d) e) (sub_nonneg.mpr u.le)) _

end BitRace.Replay.Composite.Clock

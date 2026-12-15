import tools.e3.WheelLimit

/-! 固定块形状的合数判据。真因子的存在不要求知道指数的分解。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
open Finset

def shape (h n : ℕ) : Prop := ∃ t : ℕ, (2^h-1)*n+1 = 2^t

def rep (h r : ℕ) := ∑ i ∈ range r, ((2:ℕ)^h)^i

theorem one (_hh : 0 < h) (r : ℕ) :
    (2^h-1)*rep h r+1 = 2^(h*r) := by
  have eq := geom_sum_mul_add ((2:ℕ)^h-1) r
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity)),mul_comm] at eq
  rw [pow_mul]
  exact eq

theorem exponent (hit : shape h n) (hh : 2 ≤ h) : ∃ r, n = rep h r := by
  obtain ⟨t,eq⟩ := hit
  have d : 2^h-1 ∣ 2^t-1 := by rw [← eq,Nat.add_sub_cancel];exact dvd_mul_right _ _
  have dv := Nat.modEq_zero_iff_dvd.mpr d
  change (2^t-1)%(2^h-1) = 0%(2^h-1) at dv
  rw [Nat.pow_sub_one_mod_pow_sub_one,Nat.zero_mod] at dv
  have e : h ∣ t := Nat.dvd_of_mod_eq_zero (by
    by_contra ne
    have a : 1 < (2:ℕ)^(t%h) := one_lt_pow₀ (by decide) ne
    omega)
  obtain ⟨r,rfl⟩ := e
  have pos : 1 < (2:ℕ)^h := one_lt_pow₀ (by decide) (by omega)
  exact ⟨r,Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2^h-1)
    (Nat.add_right_cancel (eq.trans (one (by omega) r).symm))⟩

theorem low (hh : 2 ≤ h) (hr : h < r) : 2^r ≤ rep h r := by
  have l : r ≤ h*(r-1) := by
    have := Nat.mul_le_mul_right (r-1) hh
    omega
  have term := single_le_sum (f:=fun i => ((2:ℕ)^h)^i) (fun _ _ => Nat.zero_le _)
    (show r-1 ∈ range r from mem_range.mpr (by omega))
  rw [← pow_mul] at term
  exact (Nat.pow_le_pow_right (by decide) l).trans term

theorem composite (hh : 2 ≤ h) (hr : h < r) : ¬ (rep h r).Prime := by
  have d := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left r h)
  rw [← one (by omega) r,Nat.add_sub_cancel] at d
  have lt := low hh hr
  have large : 1 < (2:ℕ)^h := one_lt_pow₀ (by decide) (by omega)
  have high := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hr
  intro prime
  have cp := (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (by omega : 0 < 2^r-1) (by omega))).symm
  have := Nat.le_of_dvd (by omega : 0 < 2^h-1) (cp.dvd_of_dvd_mul_right d)
  omega

theorem sound (hh : 2 ≤ h) (big : h*h < n.size) (hit : shape h n) : ¬ n.Prime := by
  obtain ⟨r,rfl⟩ := exponent hit hh
  apply composite hh
  by_contra! le
  have small := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.mul_le_mul_left h le)
  rw [← one (by omega) r] at small
  have large : 1 < (2:ℕ)^h := one_lt_pow₀ (by decide) (by omega)
  have := Nat.le_mul_of_pos_left (rep h r) (by omega : 0 < 2^h-1)
  have := Nat.lt_size.mp big
  omega

end BitRace.Replay.Composite.Early

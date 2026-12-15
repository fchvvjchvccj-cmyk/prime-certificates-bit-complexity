import tools.e3.IntervalLive

/-! 一张远短于漏筛范围、但含有超过 b² 个素数的表。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}
variable {b : ℕ}

def width (b : ℕ) := 2*b.size+b.size.size+2
def cutoff (b : ℕ) := 2^width b

theorem short (hb : 131072 ≤ b) :
    cutoff b ≤ 2^(b/53) ∧ cutoff b ≤ 32*b^2*b.size := by
  have h := narrow hb
  have pos := Nat.size_pos.mpr (show 0 < b by omega)
  have ge : b.size.size ≤ b.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have bound (a : ℕ) (ha : 0 < a) : 2^a.size ≤ 2*a := by
    have z := Nat.size_pos.mpr ha
    have k := Nat.lt_size.mp (show a.size-1 < a.size by omega)
    rw [show a.size = a.size-1+1 by omega,pow_succ]
    omega
  unfold cutoff width
  constructor
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [pow_add,pow_add,mul_comm 2 b.size,pow_mul]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left
      (bound b (by omega)) 2) (bound _ pos))).trans
    exact le_of_eq (by ring)

theorem numerous (b : ℕ) : b^2 < (cutoff b).primesLE.card := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have lo : 2 ≤ width b := by unfold width;omega
  have size : 4 ≤ cutoff b := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have base := Chebyshev.pi_ge_of_four_le size
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have big : (0:ℝ) < Real.log ↑(cutoff b) := Real.log_pos (by exact_mod_cast (by omega : 1 < cutoff b))
  have lim : b^2*width b < cutoff b := by
    have a := Nat.lt_size_self b.size
    have ge : b.size.size ≤ b.size := Nat.size_le.mpr Nat.lt_two_pow_self
    have lt : width b ≤ 2^b.size.size*2^2 := by unfold width;omega
    have b2 := Nat.pow_lt_pow_left (Nat.lt_size_self b) (by decide : 2 ≠ 0)
    apply (Nat.mul_lt_mul_of_pos_right b2 (show 0 < width b by omega)).trans_le
    rw [cutoff,width,pow_add,pow_add,mul_comm 2 b.size,pow_mul,mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold width at lt;omega)
  have key : ((b:ℝ)^2) < (cutoff b).primeCounting := by
    apply lt_of_lt_of_le _ base
    rw [lt_div_iff₀ big]
    have eq : Real.log ↑(cutoff b) = ↑(width b)*Real.log 2 := by
      rw [cutoff,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    rw [eq,← mul_assoc]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast lim) pos
  exact_mod_cast key

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval

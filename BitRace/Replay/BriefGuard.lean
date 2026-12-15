import BitRace.AtomRace

/-! For genuinely short marked words the fixed twelfth-power guard
can eject at most one distinct word on a prime, before any accounting
for overwritten random bits. The bound is uniform in the radix. -/
namespace BitRace.Brief
open Marked.MontGuard

variable {p K : ℕ} {z w : Bits}

theorem short_raw (len : 12*(z.length+4) < p.size) :
    0 < Marked.base z ∧ Marked.base z < p ∧ (Marked.base z)^12 < p := by
  obtain ⟨a,b⟩ := Marked.interval z
  have pos := lt_of_lt_of_le (by positivity) a
  have small : (Marked.base z)^12 < p := by
    apply lt_of_lt_of_le (Nat.pow_lt_pow_left b (by decide : 12 ≠ 0))
    rw [← pow_mul,mul_comm]
    exact Nat.lt_size.mp len
  exact ⟨pos,lt_of_le_of_lt (Nat.le_self_pow (by decide) _) small,small⟩

theorem exit_power (hp : p.Prime) (len : 12*(z.length+4) < p.size)
    (bad : Frame.reject K p (Marked.base z) = true) :
    ((Marked.base z : ZMod p)*Dispatch.scale K p)^12 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,_⟩ := short_raw len
  have h := (exit_iff hp a b).mp bad
  rw [decode,ZMod.natCast_zmod_val] at h
  exact orderOf_dvd_iff_pow_eq_one.mp h

theorem only_one (hp : p.Prime) (hb : 2048 ≤ p.size)
    (lz : 12*(z.length+4) < p.size) (lw : 12*(w.length+4) < p.size)
    (a : Frame.reject K p (Marked.base z) = true)
    (b : Frame.reject K p (Marked.base w) = true) : z = w := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (exit_power hp lz a).trans (exit_power hp lw b).symm
  rw [mul_pow,mul_pow] at h
  have same := mul_right_cancel₀ (pow_ne_zero 12 (Dispatch.scale_ne hp hb K)) h
  rw [← Nat.cast_pow,← Nat.cast_pow,ZMod.natCast_eq_natCast_iff] at same
  have integer := same.eq_of_lt_of_lt (short_raw lz).2.2 (short_raw lw).2.2
  exact Marked.injective ((Nat.pow_left_inj (by decide : 12 ≠ 0)).mp integer)

theorem one_live (hp : p.Prime) (hb : 2048 ≤ p.size) (K : ℕ) :
    ∃ z : Bits, z.length = 1 ∧ Frame.reject K p (Marked.base z) = false := by
  by_cases a : Frame.reject K p (Marked.base [false]) = true
  · refine ⟨[true],rfl,Bool.eq_false_iff.mpr ?_⟩
    intro yes
    have h := only_one hp hb (z := [false]) (w := [true]) (by simp;omega) (by simp;omega) a yes
    cases h
  · exact ⟨[false],rfl,Bool.eq_false_iff.mpr a⟩

end BitRace.Brief

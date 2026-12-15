import BitRace.SeedRace

/-! Adjacent short windows have the same sign on a fixed multiplier.
Adding the lower bounds before squaring permits a longer interval. -/
namespace BitRace.ShortSeeds.Fiber
open Finset

variable {M T s J D L t : ℕ} {g : ZMod M}

theorem concat (f : ZMod M → ℚ) (a b : ℕ) (c : ZMod M) (t : ℕ) :
    run (a+b) f c (c*t) = run a f c (c*t) + run b f c (c*(t+a:ℕ)) := by
  unfold run
  rw [sum_range_add]
  congr 1
  exact sum_congr rfl fun i _ => by push_cast;ring_nf

theorem long_signed (hs : 1 ≤ s) (hT : 2 ≤ T)
    (span : (3*(J+1))^(2*s) ≤ T^(s-1)) (max : t+T*L ≤ T*J)
    (pos : 0 < D) (eq : g^D = 1) (seed : Generated g T) (u : (ZMod M)ˣ)
    (c : ZMod M) (hz : color g u c ≠ 0) :
    ((T*L:ℕ):ℚ) ≤ (s:ℚ) * (color g u c * run (T*L) (color g u) c (c*t)) := by
  induction L with
  | zero => simp [run]
  | succ L ih =>
    rw [Nat.mul_succ] at max ⊢
    have p := ih (by omega)
    have q := signed hs hT span (by omega : t+T*L ≤ T*J) pos eq seed u c hz
    rw [concat,Nat.cast_add]
    linarith only [p,q]

theorem long_signal (hs : 1 ≤ s) (hT : 2 ≤ T)
    (span : (3*(J+1))^(2*s) ≤ T^(s-1)) (max : t+T*L ≤ T*J)
    (pos : 0 < D) (eq : g^D = 1) (seed : Generated g T) (u : (ZMod M)ˣ) (c : ZMod M) :
    ((T*L:ℕ):ℚ)^2 * color g u c ^ 2 ≤
      (s:ℚ)^2 * run (T*L) (color g u) c (c*t) ^ 2 := by
  by_cases zero : color g u c = 0
  · rw [zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  have one : color g u c ^ 2 = 1 := by
    rcases (color_cases g u c).resolve_left zero with h|h <;> norm_num [h]
  have h := long_signed hs hT span max pos eq seed u c zero
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℚ) _) h 2
  rw [mul_pow,mul_pow,one,one_mul] at sq
  rwa [one,mul_one]

end BitRace.ShortSeeds.Fiber

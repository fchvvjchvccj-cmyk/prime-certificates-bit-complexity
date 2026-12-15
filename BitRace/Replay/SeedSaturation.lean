import BitRace.Replay.SeedLong
import BitRace.Replay.SeedFiber

namespace BitRace.ShortSeeds.Fiber
open Finset
variable {M T s U D L : ℕ} [NeZero M] {g : ZMod M}

theorem long_moment (prev : Earlier g) (pos : 0 < D) (eq : g^D = 1)
    (u : (ZMod M)ˣ) (le : L ≤ M) :
    ∑ c, ∑ x, run L (color g u) c x ^ 2 = L * (M * mass (color g u)) := by
  apply moment
  intro i hi j hj ne z
  apply cancel prev pos eq
  intro h
  have cast := add_right_cancel (sub_eq_zero.mp h)
  exact ne (((ZMod.natCast_eq_natCast_iff _ _ _).mp cast).eq_of_lt_of_lt
    (hj.trans_le le) (hi.trans_le le))

theorem saturated (prev : Earlier g) (hs : 1 ≤ s) (hT : 2 ≤ T) (enough : s^2 < T)
    (span : (3*(2*U+1))^(2*s) ≤ T^(s-1))
    (cover : s^2*M < (T*U)^2)
    (pos : 0 < D) (eq : g^D = 1) (seed : Generated g T) :
    ∀ u : (ZMod M)ˣ, member g u := by
  by_cases small : M < T*U
  · apply fill hs hT enough span _ pos eq seed
    calc
      s^2*M < T*M := Nat.mul_lt_mul_of_pos_right enough (NeZero.pos _)
      _ ≤ T*(T*U) := Nat.mul_le_mul_left _ small.le
      _ ≤ _ := by nlinarith [Nat.zero_le (T^2*U)]
  let L := T*U
  have fits : L ≤ M := le_of_not_gt small
  have lp : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro z
    change s^2*M < L^2 at cover
    rw [z] at cover
    simp at cover
  intro u
  by_contra bad
  let f := color g u
  have mf : 0 < mass f := by
    have one : f 1 = 1 := color_one bad
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨1,mem_univ _,by rw [one];norm_num⟩
  have max (t : ℕ) (h : t < L) : t+T*U ≤ T*(2*U) := by
    change t < T*U at h
    rw [show T*(2*U) = T*U+T*U by ring]
    omega
  have le := sum_le_sum (s := univ) (fun c _ =>
    rows_lower (T := L) fits pos eq u c
      (fun t h => long_signal hs hT span (max t h) pos eq seed u c))
  rw [← mul_sum,← mul_sum,← mul_sum,long_moment prev pos eq u fits] at le
  change (L:ℚ)*((L:ℚ)^2*mass f) ≤ (s:ℚ)^2 * (L * (M*mass f)) at le
  have rat : (s:ℚ)^2*M < (L:ℚ)^2 := by exact_mod_cast cover
  have good : 0 < (L:ℚ)*mass f := by positivity
  nlinarith only [le,mul_lt_mul_of_pos_right rat good]

end BitRace.ShortSeeds.Fiber

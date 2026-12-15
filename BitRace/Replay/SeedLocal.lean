import BitRace.Replay.SeedSaturation

/-! Each smaller divisor gets the same seeds by reduction. -/
namespace BitRace.ShortSeeds.Fiber

variable {M T s U D : ℕ}

theorem fill_small (hs : 1 ≤ s) (hT : 2 ≤ T) (enough : s^2 < T)
    (span : (3*(2*U+1))^(2*s) ≤ T^(s-1)) (pos : 0 < D)
    (M : ℕ) (nz : 0 < M) (cover : s^2*M < (T*U)^2) {g : ZMod M}
    (eq : g^D = 1) (seed : Generated g T) :
    ∀ u : (ZMod M)ˣ, member g u := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    let : NeZero M := ⟨nz.ne'⟩
    apply saturated _ hs hT enough span cover pos eq seed
    intro d hd lt dv
    let : NeZero d := ⟨by omega⟩
    let φ := ZMod.castHom dv (ZMod d)
    have small := (Nat.mul_le_mul_left (s^2) lt.le).trans_lt cover
    apply ih d lt (by omega) small
    · rw [← map_pow,eq,map_one]
    · intro i hi le
      obtain ⟨k,h⟩ := seed i hi le
      exact ⟨k,by rw [← map_pow,h,map_natCast]⟩

theorem local_units {n : ℕ} (hn : 1 < n) (hs : 1 ≤ s) (hT : 2 ≤ T)
    (enough : s^2 < T) (span : (3*(2*U+1))^(2*s) ≤ T^(s-1))
    (ok : Rich n T) (hm : 1 < M) (dv : M ∣ n) (cover : s^2*M < (T*U)^2) :
    IsCyclic (ZMod M)ˣ ∧ M.totient ∣ n-1 := by
  let : NeZero M := ⟨by omega⟩
  obtain ⟨g,eq,seed⟩ := ok
  let φ := ZMod.castHom dv (ZMod M)
  have main : (φ g)^(n-1) = 1 := by rw [← map_pow,eq,map_one]
  have mapped : Generated (φ g) T := by
    intro i hi le
    obtain ⟨a,ha⟩ := seed i hi le
    exact ⟨a,by rw [← map_pow,ha,map_natCast]⟩
  have pos : 0 < n-1 := by omega
  exact consequence pos main (fill_small hs hT enough span pos M (by omega) cover main mapped)

end BitRace.ShortSeeds.Fiber

import BitRace.Replay.PowerClock
import BitRace.Replay.PowerExact

/-! A concrete pruning rule for direct-scan candidates at the
first large input size. No universal time lower bound is claimed. -/
namespace BitRace.PowerClass.Lower
open Sign
variable {n t h e m : ℕ} {S : Stock m} {G : Network m}

theorem floor (a : ℕ) (ha : 32767 ≤ a) : 32748 ≤ a-(a.size+4) := by
  have step : a < 2^(a-32752) := by
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [show j+1-32752=j-32752+1 by omega,pow_succ]
      omega
  have := Nat.size_le.mpr step
  omega

set_option exponentiation.threshold 32748 in
theorem boundary (odd : Odd n) (ok : G.Valid n t S) (lim : Limited n 2 G)
    (job : End n G.base) (hb : 131072 ≤ n.size) :
    2^32748 < period n G.base := by
  have ok' := network ok lim odd (dvd_refl _)
  have size := Focus.Sample.logarithm hb
  have step : 20*n.size.size*2 ≤ n.size := by
    have q : 2 ≤ n.size.size^2 := by nlinarith [size.1]
    have p := Nat.mul_le_mul_left n.size.size q
    nlinarith [size.2]
  have wide := (enumeration ok' (by decide) job hb step).1
  have hi := wide.trans (Nat.pow_lt_pow_left (Nat.lt_size_self _) (by decide : 2 ≠ 0))
  rw [← pow_mul] at hi
  have dim := Nat.size_le.mpr hi
  have pos : 0 < (2:ℕ) := Nat.succ_pos _
  have bound := floor ((G.base.size-1)/2) (by omega)
  exact (Nat.pow_le_pow_right pos bound).trans_lt (sign_bits ok' job hb)

theorem gate (odd : Odd n) (ok : G.Valid n t S) (lim : Limited n e G)
    (pos : 0 < e) (even : 2 ∣ e) (job : End n G.base) (hb : n.size = 131072)
    (le : e ≤ 364) :
    CM.V n.size+2*n.size < period n G.base := by
  have size : n.size.size = 18 := by rw [hb];decide
  exact (barrier odd ok lim pos even job (by omega) (by rw [size];omega)).2.2.2

theorem escape (odd : Odd n) (hb : 131072 ≤ n.size) (T : Replay.Tree)
    (paid : T.Pays n.size) : ∃ z ∈ T.good, ¬ Visit n (T.cost z) := by
  by_contra! all
  exact no_retry odd hb T all paid

end BitRace.PowerClass.Lower

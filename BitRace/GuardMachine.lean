import BitRace.Replay.GuardWiring
import BitRace.Replay.GuardShare
import BitRace.RawOrder

/-! The concrete guard has no operation tape. It enters the reject
continuation iff the decoded twelfth power is one on units, and restores
the input sheet on both branches. -/
namespace BitRace.Marked.MontGuard
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont Replay

variable {K N n x y g : ℕ} {S : Type} {e : Lane K ≃ Column (width K)}
    {d : Ext K} {go : Bool → S} {next : S → Cmd (Board K ⊕ S)}
    {u a b : Bits} {tree : Tree}

/-- A true exit may reject on every input. On prime inputs the converse
also holds, so there is no loss beyond the screened order classes. -/
theorem blocks_order {g x n : ℕ} (bad : orderOf (g : ZMod n) ∣ 12) :
    decide (g^12*x ≡ x [MOD n]) = true := by
  apply decide_eq_true
  simpa only [one_mul] using (power_one_iff.mp (orderOf_dvd_iff_pow_eq_one.mp bad)).mul_right x

theorem exit_iff {p g x : ℕ} (hp : p.Prime) (pos : 0 < x) (lt : x < p) :
    decide (g^12*x ≡ x [MOD p]) = true ↔ orderOf (g : ZMod p) ∣ 12 := by
  refine ⟨fun h => ?_,blocks_order⟩
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos lt)
  rw [orderOf_dvd_iff_pow_eq_one,power_one_iff]
  apply Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one
  simpa only [one_mul] using of_decide_eq_true h

/-- The right input of the last Montgomery multiplication is x itself.
Thus the only representative congruent to x that can occur is x. -/
theorem single_match {t : ℕ} (hx : x < n) (last : t < x+n)
    (out : t ≡ g^12*x [MOD n]) :
    decide (t=x) = decide (g^12*x ≡ x [MOD n]) := by
  have h : t = x ↔ g^12*x ≡ x [MOD n] := by
    constructor
    · rintro rfl; exact out.symm
    · intro eq
      exact ((compare_iff hx (by omega)).mp (out.trans eq)).resolve_right last.ne
  apply Bool.eq_iff_iff.mpr
  rwa [decide_eq_true_eq,decide_eq_true_eq]

theorem execute (hN : 0 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N)
    (hx : x < n) (rep : x ≡ g*(2^K)^N [MOD n])
    (r : Runs (table e d go next) (.inr (go (decide (g^12*x ≡ x [MOD n])))) u
      (stack (sheet e d N 0 0 n x 0 x) a) b tree) :
    Runs (table e d go next) (beginAt K 0) u
      (stack (sheet e d N 0 y n x 0 x) a) b (timed (total K N) tree) := by
  have h1 : Mont.Represents K N n g 1 x := by simpa only [Mont.Represents,pow_one] using rep
  rw [total,timed_add]
  refine last_mul (ops := [false,true,false,false]) (chain e d go next)
    hN ho hR (by omega) h1 (by omega) h1 ?_
  intro t ht last out
  have h13 : t ≡ g^13*(2^K)^N [MOD n] := out
  have eq := single_match hx last (output_eq rep h13)
  refine compare_run (comparator e d go next) (by omega) (by omega) ?_
  rw [eq]
  exact r

theorem complete_pass (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (ho : Odd n) (hx : x < n)
    (r : Runs (table e d go next)
      (.inr (go (decide ((decode n ((2^K)^limbs n.size K) x)^12*x ≡ x [MOD n])))) u
      (stack (sheet e d (limbs n.size K) 0 0 n x 0 x) a) b tree) :
    Runs (table e d go next) (beginAt K 0) u
      (stack (sheet e d (limbs n.size K) 0 y n x 0 x) a) b
      (timed (total K (limbs n.size K)) tree) ∧
    64 * total K (limbs n.size K) ≤ n.size^2 := by
  have enc := represented (x := x) (show 0 < n by omega)
    (((Nat.coprime_two_right.mpr ho).pow_right K).pow_right (limbs n.size K)).symm
  have hN := (layout hk hb).1
  exact ⟨execute (by omega) ho (fits hk hb) hx enc r, circuit_share hk hb⟩

end BitRace.Marked.MontGuard

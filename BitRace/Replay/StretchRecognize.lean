import BitRace.Replay.StretchSpot

/-! The arming flag is equivalent to a positive selected integer, not
merely implied by it. Both statements are independent of the sample bits. -/
namespace BitRace.PowerClass.Stretch.Nineteen

variable {K : ℕ} (F : Feeder Control Slot K)
  (step : ∀ q z v, (F q z v).1 = update K q z)

include step in
theorem high_seen (J n x : ℕ) (q : Control) (phase : q.1 = false) :
    (build F q J n x).1.2.1 = true ↔ q.2.1 = true ∨ 0 < marked K J n := by
  induction J generalizing n x q with
  | zero => simp [build,marked]
  | succ J ih =>
    rw [build,step,ih _ _ _ rfl,marked]
    change ((q.2.1 || (!q.1 && decide (n % 2^K = 152))) = true ∨ _) ↔ _
    rw [phase,Bool.not_false,Bool.true_and,Bool.or_eq_true,decide_eq_true_eq]
    have multi : 0 < 2^K*marked K J (n/2^K) ↔ 0 < marked K J (n/2^K) := by
      rw [Nat.mul_pos_iff_of_pos_left (by positivity)]
    unfold bit
    by_cases r : n % 2^K = 152
    · simp [r]
    · simp [r,multi]

include step in
theorem seen (J n x : ℕ) :
    (build F beginState J n x).1.2.1 = true ↔ 0 < extract K J n := by
  cases J with
  | zero => simp [beginState,build,extract,marked]
  | succ J =>
    rw [build,step,high_seen F step _ _ _ _ rfl,extract,Nat.add_sub_cancel,
      Nat.mul_pos_iff_of_pos_left (by positivity)]
    simp only [update,beginState,Bool.not_true,Bool.false_and,Bool.false_or,Bool.false_eq_true,false_or]

theorem active_iff {J n x : ℕ} (fit : n < (2^K)^J) :
    activate (build (feeder K) beginState J n x).1 = true ↔
      0 < extract K J n ∧ n % 19 = 4 := by
  rw [activate,Bool.and_eq_true,seen (feeder K) (fun _ _ _ => rfl),
    decide_eq_true_eq,residue fit]
  change (_ ∧ (0:Slot)+1*n = 4) ↔ _
  rw [one_mul,zero_add]
  exact and_congr Iff.rfl (ZMod.natCast_eq_natCast_iff' n 4 19)

end BitRace.PowerClass.Stretch.Nineteen

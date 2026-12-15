import BitRace.Replay.BoxCut

/-! 任一边界到达就停止。只计商的数量，不等于双栈指令数。零结果不能作素性证据。 -/
namespace BitRace.AffineBox.Cut

variable {n H u v A B f : ℕ} {g : ZMod n}

def walk (H : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | t+1, u, v, A, B =>
    if H < B then false
    else if v ≤ H then true
    else walk H t v (u%v) B (A+(u/v)*B)

theorem walk_iff (h : Basis g u v A B) (hu : H < u) (fuel : H < 2^(f/2)*B) :
    walk H f u v A B = true ↔ Short g H := by
  induction f using Nat.strong_induction_on generalizing g u v A B with
  | ind f ih =>
    by_cases passed : H < B
    · cases f <;> simp [walk,passed,beyond h hu passed]
    obtain _ | _ | f := f
    · simp at fuel
      exact (passed fuel).elim
    · simp at fuel
      exact (passed fuel).elim
    rw [walk,ite_eq_right passed]
    by_cases small : v ≤ H
    · simp [small,at_cut h hu small,le_of_not_gt passed]
    rw [ite_eq_right small]
    have hv := lt_of_not_ge small
    have a := advance h (by omega)
    rw [← flip (g := g)]
    let C := A+(u/v)*B
    by_cases stop : H < C
    · rw [walk,ite_eq_left stop]
      simp [beyond a hv stop]
    rw [walk,ite_eq_right stop]
    by_cases last : u%v ≤ H
    · rw [ite_eq_left last]
      exact iff_of_true rfl ((at_cut a hv last).mpr (le_of_not_gt stop))
    rw [ite_eq_right last]
    have hr := lt_of_not_ge last
    have b := advance a (by omega)
    rw [← flip (g := -g)]
    apply ih f (by omega) b hr
    have dbl : 2*B ≤ B+(v/(u%v))*C := by
      have le : B ≤ C := a.le
      have more := Nat.le_mul_of_pos_left C (Nat.div_pos a.lt.le (by omega))
      omega
    rw [show (f+2)/2 = f/2+1 by omega,pow_succ,mul_assoc] at fuel
    exact fuel.trans_le (Nat.mul_le_mul_left _ dbl)

def probe (g : ZMod n) (H : ℕ) := walk H (2*H.size) n g.val 0 1

theorem probe_iff (hn : H < n) : probe g H = true ↔ Short g H := by
  rw [probe,walk_iff (initial (by omega) g) hn,flip]
  simpa using Nat.lt_size_self H

end BitRace.AffineBox.Cut

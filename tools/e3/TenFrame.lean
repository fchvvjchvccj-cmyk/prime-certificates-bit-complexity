import tools.e3.JetDeadline
import LucasEight

/-! 双标记从起点到最后一次平方均不触发八列驻留的早退。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame

open BitRace.EF.Criterion BitRace.EF.Criterion.LucasWatch ShapeTest.Power
open BitRace.Marked.MontGuard

abbrev input := ones exponent
def value (c : Bool) := decode input ((2^16384)^10) (Marked.base [c])

theorem no_flag (c : Bool) (j : ℕ) :
    LucasWatch.done (LucasWatch.flags input ((value c)^(2^j))) = false := by
  have h := no_exit c j
  simp only [size_ones,clock_example.1] at h
  simp only [LucasWatch.done,LucasWatch.flags,ite_true,Bool.false_eq_true,ite_false,Bool.or_eq_false_iff]
  exact ⟨decide_eq_false h.2,decide_eq_false h.1⟩

theorem full_use (n v t : ℕ) (h : ∀ j : ℕ, LucasWatch.done (LucasWatch.flags n (v^(2^j))) = false) :
    used n v t=t+1 := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    have next (j : ℕ) : LucasWatch.done (LucasWatch.flags n ((v^2)^(2^j))) = false := by
      rw [← pow_mul,← pow_succ'];exact h (j+1)
    rw [used,show LucasWatch.done (LucasWatch.flags n (v^2))=false by simpa using h 1,ite_eq_right (by decide),ih _ next]
    omega

theorem bill (c : Bool) (t : ℕ) :
    LucasFocus.outward 10 + LucasFocus.inward 10 +
      (if LucasWatch.done (LucasWatch.flags input (value c)) then 0 else
        t+1+LucasHandoff.bill 16384 8 10 t (used input (value c) t)) =
      3080308 + 1966182*(t+1) := by
  rw [full_use _ _ _ (no_flag c),show LucasWatch.done (LucasWatch.flags input (value c))=false by simpa using no_flag c 0]
  have h : LucasHandoff.bill 16384 8 10 t (t+1) = LucasCache.total 16384 8 10 (t+1) := by
    simp [LucasHandoff.bill,LucasStop.lag,LucasStop.charge,LucasCache.total,add_assoc]
  rw [ite_eq_right (by decide),h,LucasCache.total_eq]
  rw [show LucasFocus.outward 10 + LucasFocus.inward 10 = 2293844 by decide +kernel]
  omega

end BitRace.Replay.Composite.JetGate.TenFrame

import tools.e3.IntervalClock
import BitRace.Replay.HalfTrial

/-! 仅在选中字上调用 0874438 的后继，不要求其余七类有后端运行。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
variable {M n p m w i r s x c : ℕ} {z : Bits}
variable {S : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
  {f : Octant.Target 16384} {hk : 6 ≤ 16384}
  (B : Selected e hk f M 3 S)

theorem same_word (h : Trap n p m) (late : Late M n (target f n) z)
    (tests : B.Tests) :
    Frame.Eighth.keep (f (MulDigit.digit 16384 n)) z = true ∧
    B.yes n z = false ∧
    Runs B.L (B.go true) []
      (stack (Mont.sheet e (Octant.codec e hk f) (limbs n.size 16384) (top 16384 n 3)
        (rest n 3) n (root n 3) 0 (Marked.base z)) []) []
      (TwoTests.ticks (B.steps n z) false) := by
  have pick := DeepHalf.pick late
  have no : B.yes n z = false :=
    (tests _ _ late.bad.live pick h.fit).trans (stages h.large late.miss).2.2.2
  have a := B.run _ _ late.bad.live pick
  rw [decide_eq_true h.fit,Half.output,nextFrame,ite_eq_left h.fit,no] at a
  exact ⟨(Frame.Eighth.OctantLink.selection f n z).symm.trans pick,no,a⟩

theorem selected_run (hm : 131072 ≤ M) (h : Trap n p m)
    (late : Late M n (target f n) z) (tests : B.Tests) :
    let J := (B.trial le_rfl hm Nat.prime_three (by decide)).job le_rfl hm
    Runs J.L J.q []
      (stack (Frame.ready e (Octant.codec e hk f) (limbs n.size 16384) n (Marked.base z)) []) []
      (TwoTests.ticks (8+(Half.price 16384 n 3+B.steps n z)) false) := by
  intro J
  have a := J.run n z late.bad.live
  have no := (same_word B h late tests).2.1
  simp only [J,Octant.Trial.job,Selected.trial,DeepHalf.pick late,ite_eq_left,no] at a
  exact a

/-- 同一路径的双轮费用。没有执行其他模幂的预设。 -/
theorem selected_over (hm : 131072 ≤ M) (h : Trap n p m)
    (late : Late M n (target f n) z) (tests : B.Tests)
    {tree : Tree} {j : ℕ}
    (path : Route B.L n (limbs n.size 16384) (B.go true)
      (stack (Mont.sheet e (Octant.codec e hk f) (limbs n.size 16384) (top 16384 n 3)
        (rest n 3) n (root n 3) 0 (Marked.base z)) []) [] tree j)
    (bits : root n 3 < 2^(j+1)) (hc : c ≤ n.size) :
    B.steps n z + 1 = tree.time [] + j*LucasPair.price 16384 (limbs n.size 16384) ∧
    15*n.size^2 ≤ B.steps n z ∧ ¬ (B.trial le_rfl hm Nat.prime_three (by decide)).Due n c := by
  obtain ⟨chosen,_,run⟩ := same_word B h late tests
  have big : 8*16384 ≤ n.size := h.big
  have hn := (BitRace.Marked.MontGuard.layout le_rfl big).1
  have a := Route.exact path h.odd (by omega) (fits le_rfl big)
  have eq := CarryTrap.Clock.unique run a
  have fee := congrArg (fun t : Tree => t.time []) eq
  simp only [TwoTests.ticks_time,timed_time] at fee
  have rate := SquarePart.Cost.last_bill le_rfl h.big h.large
    (Half.square Nat.prime_three h.large).1 h.fit bits
  have pos := tree.time_pos []
  have paid : 15*n.size^2 ≤ B.steps n z := by omega
  refine ⟨fee,paid,?_⟩
  intro ok
  have due := ((B.due le_rfl hm Nat.prime_three (by decide) n c).mp ok) z late.bad.live chosen
  have := SquarePart.Cost.strict (K:=16384) (by omega) hc paid
  omega

end BitRace.Replay.Composite.DuoStop.Growing.Interval

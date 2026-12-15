import tools.e3.TenGate

/-! 从真实五轨入口到拒绝停机。对实现同一十列行为的后端，接回原抽样树计费。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch ShapeTest.Power
open LucasSweep (Codec Full)
open BitRace.Marked.MontGuard
open Focus Ternary
variable {S : Type}

theorem frame_stop (e : Full 16384) (ext : Mont.Ext 16384) (d : Codec 16384)
    (exit : S) (next : S → Cmd (Gate.Addr 16384 10 S)) (c : Bool) (u a b : Bits) :
    Runs (LucasFocus.program e ext d (fun _ => Gate.entry d exit) (Gate.code d exit next))
      (LucasFocus.go (.begin none)) u
      (stack (Frame.ready e ext 10 input (Marked.base [c])) a) b
      (timed 2785384 (.halt false)) := by
  have big : 131072 ≤ input.size := by rw [input,size_ones];decide
  have pn : 1 < input := lt_of_lt_of_le (by decide : 1 < 2^1)
    (Nat.lt_size.mp (show 1 < input.size by rw [input,size_ones];decide))
  have col : LucasWatch.columns 16384 input=10 := by rw [LucasWatch.columns,input,size_ones];decide
  have fit := LucasWatch.fit (by decide : 0 < 16384) (show 0 < input from Nat.zero_lt_of_lt pn)
  rw [col] at fit
  have room {n x r : ℕ} (h : 4*n ≤ r) (p : 1 < n) (a : x < 2*n) : x < r ∧ n < r := by omega
  have h := room fit.2.1 pn (marker_bound big c)
  have r := Gate.stop (u:=u) (a:=a) (b:=b) d exit next h.1 h.2 (sample_clear c)
  have q := LucasFocus.passed e ext d (fun _ => Gate.entry d exit) (Gate.code d exit next)
    (X:=Marked.base [c]) pn h.2 (no_auto (by decide : 2 ≤ exponent)) r
  rw [← timed_add,show LucasFocus.outward 10 + LucasFocus.inward 10 +
      LucasCache.span 16384 10=2785384 by decide +kernel] at q
  exact q

variable {M : ℕ} {Q : Type} {e : Full 16384} {ext : Mont.Ext 16384}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep 16384) M (Sample.width 0) S}
    {hk : 16384 ≤ 16384} {hm : 8*16384 ≤ M}
    {P : OddPlan (Front (Coin.Place 16384 M Q S))}

def Intercepts (T : Focus.Engine e ext (Brief.keep 16384) M (Sample.width 0) S) :=
  ∀ c : Bool, Runs T.L T.q [] (stack (Frame.ready e ext 10 input (Marked.base [c])) []) []
    (timed 2785384 (.halt false))

theorem exact_gate (ok : Installed (Coin.backend D T hk hm) P) (le : M ≤ exponent)
    (wheel : D.kill input=false) (h : Intercepts T) (c : Bool) (tail : Bits) :
    (P.plan.tree input).time (c::tail)+1=4078483467 ∧
    (P.plan.tree input).accept (c::tail)=false := by
  have r := T.run input [c] (live le c)
  rw [show input.size=exponent from size_ones _,clock_example.1] at r
  have eq := CarryTrap.Clock.unique r (h c)
  have fee := congrArg (fun t : Tree => t.time []) eq
  have ans := congrArg (fun t : Tree => t.accept []) eq
  have no : T.yes input [c]=false := by
    simp only [TwoTests.ticks_accept,Ternary.accept_ticks,Tree.accept,List.isEmpty_nil,Bool.and_true] at ans
    exact ans
  have tm : T.steps input [c]+1 = 2785384+1 := by
    simp only [TwoTests.ticks_time,timed_time,Tree.time] at fee
    exact fee
  constructor
  · rw [(charged ok le wheel).2]
    omega
  have odd : Odd input := odd_ones exponent_prime.pos
  have pn : 1 < input := lt_of_lt_of_le (by decide : 1 < 2^1)
    (Nat.lt_size.mp (show 1 < input.size by rw [input,size_ones];decide))
  obtain ⟨_,_,g⟩ := fallback ok odd pn counter.2.2.1
  rw [(g _).1]
  apply Bool.eq_false_iff.mpr
  intro a
  obtain ⟨y,eq',yes⟩ := (Coin.right (work:=D.work T input) (answer:=D.answer T input) (c::tail)).mp a
  cases eq'
  rw [(D.missed T wheel _).1,T.yes_iff (live le c).1 (Coin.length input c)] at yes
  exact Bool.false_ne_true (no.symm.trans yes.2)

end BitRace.Replay.Composite.JetGate.TenFrame

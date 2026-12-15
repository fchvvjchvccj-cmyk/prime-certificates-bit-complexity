import tools.e3.TenEntry

/-! 专用十列窗口保留任意后继，固定长度下的上界单独检查。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep ShapeTest.Power
open LucasSweep (Codec Full ready)
open LucasSegment.Band
open LucasWatch (Verdict)
open BitRace.Marked.MontGuard

noncomputable abbrev compact (D : LucasPhase.Driver 16384) (e : Full 16384) :=
  LucasWindowScan.window 10 D e

theorem run_compact {S : Type} (D : LucasPhase.Driver 16384) (hh : D.len = 8) (e : Full 16384) (ext : Mont.Ext 16384) (d : Codec 16384)
    (t : ℕ) (exit : Verdict → S) (next : S → Cmd (LucasSegment.Band.Addr (compact D e) t S))
    (c : Bool) (tree : Tree) (n v : ℕ)
    (odd : Odd n) (big : 131072 ≤ n.size) (pn : 1 < n)
    (sz : LucasWatch.columns 16384 n=10)
    (hv : Marked.base [c] ≡ (2^16384)^10 * v [MOD n])
    (missed : Early.auto n=false)
    (never : ∀ j : ℕ, LucasWatch.done (LucasWatch.flags n (v^(2^j))) = false)
    (cont : ∀ z : ℕ, z < 2*n → z ≡ (2^16384)^10*v^(2^(t+1)) [MOD n] →
      Runs (LucasSegment.Band.code (compact D e) d t exit next)
        (LucasSegment.Band.jump (compact D e) (exit (LucasWatch.flags n (v^(2^(t+1)))))) []
        (stack (ready d 10 z n) []) [] tree) :
    Runs (LucasFocus.program e ext d (LucasSegment.Band.enter (compact D e) d t exit) (LucasSegment.Band.code (compact D e) d t exit next))
      (LucasFocus.go (.begin none)) []
      (stack (BitRace.Frame.ready e ext 10 n (Marked.base [c])) []) []
      (timed (3080308 + 1966182*(t+1)) tree) := by
  have fit := LucasWatch.fit (by decide : 0 < 16384) odd.pos
  rw [sz] at fit
  let j := if LucasWatch.done (LucasWatch.flags n v) then 0 else LucasWatch.used n v t
  have hj : j=t+1 := by
    unfold j
    rw [full_use _ _ _ never,show LucasWatch.done (LucasWatch.flags n v)=false by simpa using never 0,
      ite_eq_right (by decide)]
  have post : ∀ z : ℕ, z < 2*n → z ≡ (2^16384)^10*v^(2^j) [MOD n] →
      Runs (LucasSegment.Band.code (compact D e) d t exit next)
        (LucasSegment.Band.jump (compact D e) (exit (LucasWatch.flags n (v^(2^j))))) []
        (stack (ready d 10 z n) []) [] tree := by rw [hj];exact cont
  have result := LucasEight.fromFrame (u:=[]) (a:=[]) (b:=[]) (tree:=tree) (N:=10) (n:=n) (x:=Marked.base [c])
    (by decide) D hh t exit e ext d next pn odd fit.2.1 fit.2.2 (marker_bound big c)
    (v:=v) hv missed post
  have clock : LucasFocus.outward 10 + LucasFocus.inward 10 +
      (if LucasWatch.done (LucasWatch.flags n v) then 0 else
        t+1+LucasHandoff.bill 16384 8 10 t (LucasWatch.used n v t)) =
      3080308 + 1966182*(t+1) := by
    rw [full_use _ _ _ never,show LucasWatch.done (LucasWatch.flags n v)=false by simpa using never 0]
    have h : LucasHandoff.bill 16384 8 10 t (t+1) = LucasCache.total 16384 8 10 (t+1) := by
      simp [LucasHandoff.bill,LucasStop.lag,LucasStop.charge,LucasCache.total,add_assoc]
    rw [ite_eq_right (by decide),h,LucasCache.total_eq]
    rw [show LucasFocus.outward 10 + LucasFocus.inward 10 = 2293844 by decide +kernel]
    omega
  rw [hh,clock] at result
  exact result

theorem sample_run {S : Type} (D : LucasPhase.Driver 16384) (hh : D.len = 8) (e : Full 16384) (ext : Mont.Ext 16384) (d : Codec 16384)
    (t : ℕ) (exit : Verdict → S) (next : S → Cmd (LucasSegment.Band.Addr (compact D e) t S))
    (c : Bool) (tree : Tree)
    (cont : ∀ z : ℕ, z < 2*input → z ≡ (2^16384)^10*(value c)^(2^(t+1)) [MOD input] →
      Runs (LucasSegment.Band.code (compact D e) d t exit next)
        (LucasSegment.Band.jump (compact D e) (exit (LucasWatch.flags input ((value c)^(2^(t+1)))))) []
        (stack (ready d 10 z input) []) [] tree) :
    Runs (LucasFocus.program e ext d (LucasSegment.Band.enter (compact D e) d t exit) (LucasSegment.Band.code (compact D e) d t exit next))
      (LucasFocus.go (.begin none)) []
      (stack (BitRace.Frame.ready e ext 10 input (Marked.base [c])) []) []
      (timed (3080308 + 1966182*(t+1)) tree) := by
  have odd : Odd input := odd_ones exponent_prime.pos
  have big : 131072 ≤ input.size := by rw [input,size_ones];decide
  have pn : 1 < input := lt_of_lt_of_le (by decide : 1 < 2^1)
    (Nat.lt_size.mp (show 1 < input.size by rw [input,size_ones];decide))
  have sz : limbs input.size 16384 = 10 := by rw [input,size_ones,clock_example.1]
  have hv := LucasWatch.marked odd 16384 (Marked.base [c])
  dsimp only at hv
  rw [sz] at hv
  have col : LucasWatch.columns 16384 input=10 := by rw [LucasWatch.columns,input,size_ones];decide
  have no : Early.auto input=false := no_auto (by decide : 2 ≤ exponent)
  have eq : Marked.base [c] ≡ (2^16384)^10 * value c [MOD input] := hv
  exact run_compact D hh e ext d t exit next c tree input (value c) odd big pn col eq no (no_flag c) cont

theorem addresses (D : LucasPhase.Driver 16384) (hh : D.len=8) (e : Full 16384)
    (S : Type) [Fintype S] (t : ℕ) (le : t+1 ≤ 5474) :
    Fintype.card (LucasSegment.Band.Addr (compact D e) t S) ≤
      Fintype.card ((LucasBridge.Mode × PC (LucasFive.Old 16384) (LucasSweep.bits 16384)) ⊕ S) :=
  LucasEight.addresses (N:=10) (by decide) (by decide) D e hh S t (by omega)

end BitRace.Replay.Composite.JetGate.TenFrame

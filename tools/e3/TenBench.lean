import tools.e3.TenFront

/-! 同一驱动器的全宽控制版本。只跑指定段，交付后立即拒绝，用于逐输入计时。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep ShapeTest.Power
open LucasSweep (Codec Full)
open BitRace.Marked.MontGuard
open Focus

abbrev hardware := (LucasEight.eight 16384).kernel
abbrev Board (t : ℕ) := LucasSegment.Band.Addr hardware t Unit

def localTime (n : ℕ) (z : Bits) (t : ℕ) :=
  let N := limbs n.size 16384
  let v := decode n ((2^16384)^N) (Marked.base z)
  if LucasWatch.done (LucasWatch.flags n v) then 0
  else t+1+LucasHandoff.bill 16384 8 N t (LucasWatch.used n v t)

theorem marker_bound {n : ℕ} (big : 131072 ≤ n.size) (c : Bool) : Marked.base [c] < 2*n := by
  have hi := Nat.lt_size.mp (show 5 < n.size by omega)
  have : Marked.base [c] ≤ 27 := by cases c <;> decide +kernel
  omega

noncomputable def bench (e : Full 16384) (d : Codec 16384) (t : ℕ) :
    LucasFocus.Job d (Brief.keep 16384) 131072 (Sample.width 0) (Board t) where
  code := LucasSegment.Band.code hardware d t (fun _ => ()) (fun _ => .halt false)
  enter := LucasSegment.Band.enter hardware d t (fun _ => ())
  yes _ _ := false
  steps n z := localTime n z t
  run n z live _ := by
    have big := live.1
    have ho := live.2.1
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (live.2.2.1.trans (Brief.one n.size))
    have hx := marker_bound big c
    have hv := LucasWatch.marked ho 16384 (Marked.base [c])
    let N := limbs n.size 16384
    have hh : 8 ≤ N := by unfold N limbs;omega
    have fit := LucasWatch.fit (by decide : 0 < 16384) ho.pos
    have hr : 4*n ≤ (2^16384)^N := fit.2.1
    have hu : (2^16384)^N ≤ 4*2^16384*n := fit.2.2
    let v := decode n ((2^16384)^N) (Marked.base [c])
    change Runs _ (LucasSegment.Band.enter hardware d t _ (LucasStop.measure d
      (LucasSweep.ready d N (Marked.base [c]) n))) [] _ [] (TwoTests.ticks (localTime n [c] t) false)
    have sig := LucasFocus.signs e d (by decide) ho hx
    dsimp only at sig
    unfold N
    rw [sig,LucasSegment.Band.enter,localTime]
    split
    · exact .halt rfl
    · rw [← Nat.add_zero (t+1 + _),← Frame.timed_ticks]
      apply LucasSegment.Band.run hardware d t (fun _ => ()) (fun _ => .halt false)
        e (by decide) ((LucasEight.eight 16384).covers e d hh) hh (by omega) ho hr hu hx (v:=v) hv
      intro _ z _ _
      exact .halt rfl

end BitRace.Replay.Composite.JetGate.TenFrame

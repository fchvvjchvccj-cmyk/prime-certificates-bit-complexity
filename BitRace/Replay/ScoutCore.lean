import BitRace.Replay.Scout

/-! 保留原五轨装帧、偶数调度及常数表。结构命中在低阶前筛之前终止，未命中后继时间完全相同。 -/

namespace BitRace.Focus.Scout
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Marked.MontGuard
variable {K n N x b M p : ℕ} {z : Bits} {Q S : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    {F : Rewrite K} {w : ℕ → ℕ}

variable (D : Scout e d M Q) (T : Engine e d F M w S)
open Dispatch

def packed := Frame.table e d (D.change T) (.inl D.start)
def program := Dispatch.table M (D.packed T) (Frame.reader .sep)

abbrev Addr (K M : ℕ) (Q S : Type) :=
  Dispatch.PC M ⊕ (Frame.Board K ⊕ (Sweep.PC (Bool × Q) (wide K) ⊕ (Board K ⊕ Option S)))

def answer (n : ℕ) (z : Bits) :=
  if n.size < M then decide n.Prime else if Odd n then D.passYes T n z else false

def work (n : ℕ) (z : Bits) :=
  if n.size < M then 3*n.size+2
  else if Odd n then 6*n.size+3+(Frame.cost K n (Marked.base z)+D.passTime T n z)
  else 3*n.size+2

theorem run_frame (hk : 16384 ≤ K) (hm : 8*K ≤ M) (lenOk : Fits F M w)
    (big : M ≤ n.size) (ho : Odd n) (len : z.length=w n.size) :
    Runs (D.packed T) (Frame.reader .sep) [] n.bits.reverse (Marked.base z).bits.reverse
      (TwoTests.ticks (Frame.cost K n (Marked.base z)+D.passTime T n z) (D.passYes T n z)) := by
  have h := D.first_run T hk hm lenOk big ho len
  have frame := Frame.load e d (D.change T) (.inl D.start) (by omega) h
  rw [Frame.timed_ticks] at frame
  exact frame

theorem run_core (hk : 16384 ≤ K) (hm : 8*K ≤ M) (lenOk : Fits F M w)
    (n : ℕ) (z : Bits) (len : z.length = w n.size) :
    Runs (D.program T) (.inl .boot) [] n.bits.reverse (Marked.base z).bits.reverse
      (TwoTests.ticks (D.work T n z) (D.answer T n z)) := by
  unfold answer work program
  by_cases tiny : n.size < M
  · rw [ite_eq_left tiny,ite_eq_left tiny]
    have h := Dispatch.small (D.packed T) (Frame.reader .sep) tiny
      (x := []) (b := (Marked.base z).bits.reverse)
    simpa only [Job.halt_ticks, Frame.timed_ticks, add_zero] using h
  rw [ite_eq_right tiny,ite_eq_right tiny]
  by_cases ho : Odd n
  · rw [ite_eq_left ho,ite_eq_left ho]
    have h := Dispatch.live (D.packed T) (Frame.reader .sep) (le_of_not_gt tiny) ho
      (D.run_frame T hk hm lenOk (le_of_not_gt tiny) ho len)
    rw [Frame.timed_ticks] at h
    exact h
  simp only [ite_eq_right ho]
  have h := Dispatch.even (D.packed T) (Frame.reader .sep) (le_of_not_gt tiny) ho
    (x := []) (b := (Marked.base z).bits.reverse)
  simpa only [Job.halt_ticks, Frame.timed_ticks, add_zero] using h


theorem missed (miss : D.kill n = false) (z : Bits) :
    D.answer T n z = T.answer n z ∧ D.work T n z = T.work n z := by
  simp only [answer,Engine.answer,work,Engine.work,Engine.front,passYes,passTime,miss,
    Bool.false_eq_true,ite_false,add_assoc]
  constructor <;> trivial

theorem short (big : M ≤ n.size) (odd : Odd n) (hit : D.kill n = true) (z : Bits) :
    D.answer T n z = false ∧ D.work T n z =
      6*n.size+3+(Frame.cost K n (Marked.base z)+trip K n.size) := by
  simp [answer,work,passYes,passTime,odd,hit,not_lt.mpr big]

theorem spared (big : M ≤ n.size) (odd : Odd n) (hit : D.kill n = true) (z : Bits) :
    let N := limbs n.size K
    D.work T n z + ((5*N+5)*trip K n.size + T.used n z) = T.work n z := by
  rw [(D.short T big odd hit z).2,Engine.work,ite_eq_right (not_lt.mpr big),ite_eq_left odd]
  unfold trip Engine.front total stepCost
  dsimp only
  ring

end BitRace.Focus.Scout

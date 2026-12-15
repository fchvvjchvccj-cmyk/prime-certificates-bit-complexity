import BitRace.Replay.FocusEngine

/-! 字长、装载费用与后继解耦。小输入、1 和偶数使用共同调度表。 -/

namespace BitRace.Focus
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Dispatch Marked.MontGuard
variable {K n p M b : ℕ} {S : Type} {w : ℕ → ℕ} {F : Rewrite K} {z : Bits}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

namespace Engine
variable (T : Engine e d F M w S)

def answer (n : ℕ) (z : Bits) :=
  if n.size < M then decide n.Prime else if Odd n then T.ok n z else false

def work (n : ℕ) (z : Bits) :=
  if n.size < M then 3*n.size+2
  else if Odd n then 6*n.size+3+(front K n z+T.used n z)
  else 3*n.size+2

def pack (K b j : ℕ) :=
  let N := limbs b K
  6*b+3+(5*b+8+N*(wide K+1)) +
    Frame.feedCost K N (j+4) + Frame.turnCost K N + total K N

theorem pack_eq (K b : ℕ) :
    Frame.prefixFee b + pack K b (WordScan.width b) = fixed K b := by
  unfold fixed pack
  dsimp only
  omega

theorem pack_mono {i j : ℕ} (h : i ≤ j) (K b : ℕ) :
    pack K b i ≤ pack K b j := by
  unfold pack Frame.feedCost
  dsimp only
  gcongr

theorem run_core (hk : 16384 ≤ K) (hm : 8*K ≤ M) (lenOk : Fits F M w)
    (n : ℕ) (z : Bits) (len : z.length = w n.size) :
    Runs T.program (.inl .boot) [] n.bits.reverse (Marked.base z).bits.reverse
      (TwoTests.ticks (T.work n z) (T.answer n z)) := by
  unfold answer work program
  by_cases tiny : n.size < M
  · rw [ite_eq_left tiny,ite_eq_left tiny]
    have h := Dispatch.small T.packed (Frame.reader .sep) tiny
      (x := []) (b := (Marked.base z).bits.reverse)
    simpa only [Job.halt_ticks, Frame.timed_ticks, add_zero] using h
  rw [ite_eq_right tiny,ite_eq_right tiny]
  by_cases ho : Odd n
  · rw [ite_eq_left ho,ite_eq_left ho]
    have h := Dispatch.live T.packed (Frame.reader .sep) (le_of_not_gt tiny) ho
      (T.run_frame hk hm lenOk (le_of_not_gt tiny) ho len)
    rw [Frame.timed_ticks] at h
    exact h
  simp only [ite_eq_right ho]
  have h := Dispatch.even T.packed (Frame.reader .sep) (le_of_not_gt tiny) ho
    (x := []) (b := (Marked.base z).bits.reverse)
  simpa only [Job.halt_ticks, Frame.timed_ticks, add_zero] using h

theorem exact_work (big : M ≤ n.size) (ho : Odd n) (len : z.length=w n.size) :
    T.work n z = pack K n.size (w n.size)+T.used n z := by
  rw [work,ite_eq_right (not_lt.mpr big),ite_eq_left ho]
  simp only [pack,front,Frame.cost,Frame.packCost,stored_length,len]
  omega

theorem yes_iff (big : M ≤ n.size) (len : z.length=w n.size) :
    T.answer n z = true ↔ live F M w n z ∧ T.yes n (F.word n z) = true := by
  cases h : Frame.reject K n (Marked.base (F.word n z)) <;>
    simp [answer,not_lt.mpr big,ok,live,h,big,len]

def Safe := ∀ n z, live F M w n z → T.yes n (F.word n z) = true → n.Prime

def Good (p k : ℕ) := ∀ D : Finset Bits,
    (∀ z ∈ D, z.length=w p.size) →
    (∀ z ∈ D, ¬ (live F M w p z ∧ T.yes p (F.word p z) = true)) →
    k*D.card < 2^w p.size

def Due (fee : ℕ → ℕ) (n c : ℕ) :=
  ∀ z, live F M w n z →
    fee n.size + pack K n.size (w n.size) + T.steps n (F.word n z) + 1 ≤ CM.V n.size+c

structure Timed {A : Type} (fee : ℕ → ℕ) (P : Plan A) : Prop where
  leaf : ∀ n z, z ∈ (P.tree n).leaves ↔ z.length=w n.size
  time : ∀ n z, z.length=w n.size → (P.tree n).time z = fee n.size+T.work n z
  accepts : ∀ n z, z.length=w n.size → (P.tree n).accept z = T.answer n z

end Engine
end BitRace.Focus

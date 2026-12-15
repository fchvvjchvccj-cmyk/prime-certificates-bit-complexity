import BitRace.Replay.FocusPass
import BitRace.Replay.FrameTight

/-! 对任意字长，统一后继的入口和真实接线。第一次整理前是原始 X，
    五次模乘、复位及后继均使用改写后的 Y。 -/

namespace BitRace.Focus
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Dispatch Marked.MontGuard
variable {K n p M b : ℕ} {S : Type} {w : ℕ → ℕ} {F : Rewrite K} {z : Bits}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}


def Fits (F : Rewrite K) (M : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ b ≥ M, F.need ≤ w b ∧ w b+4 < b

def live (F : Rewrite K) (M : ℕ) (w : ℕ → ℕ) (n : ℕ) (z : Bits) : Prop :=
  M ≤ n.size ∧ Odd n ∧ z.length = w n.size ∧
  Frame.reject K n (Marked.base (F.word n z)) = false

structure Engine (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (F : Rewrite K) (M : ℕ) (w : ℕ → ℕ) (S : Type) where
  L : S → Cmd S
  q : S
  yes : ℕ → Bits → Bool
  steps : ℕ → Bits → ℕ
  run : ∀ n z, live F M w n z → Runs L q []
    (stack (Frame.ready e d (limbs n.size K) n (Marked.base (F.word n z))) []) []
    (TwoTests.ticks (steps n (F.word n z)) (yes n (F.word n z)))

namespace Engine
variable (T : Engine e d F M w S)

def guardCode := Marked.MontGuard.table e d (branch T.q) (Dispatch.after K T.L)
def change := code e d F (branch T.q) (Dispatch.after K T.L)
def packed := Frame.table e d T.change (.inl (launch K))

abbrev Addr (K M : ℕ) (S : Type) :=
  Dispatch.PC M ⊕ (Frame.Board K ⊕ (Setup K ⊕ (Board K ⊕ Option S)))

def program := Dispatch.table M T.packed (Frame.reader .sep)

theorem resume {s : S} {u a b : Bits} {t : Tree} (h : Runs T.L s u a b t) :
    Runs T.guardCode (.inr (some s)) u a b t := by
  have aux (s : S) : T.guardCode (.inr (some s)) = into K (T.L s) := rfl
  induction h with
  | halt h => exact .halt (by rw [aux,h];rfl)
  | read h _ ih => exact .read (by rw [aux,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [aux,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [aux,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [aux,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [aux,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [aux,h];rfl) ih

def used (n : ℕ) (z : Bits) :=
  if Frame.reject K n (Marked.base (F.word n z)) then 0 else T.steps n (F.word n z)

def ok (n : ℕ) (z : Bits) :=
  if Frame.reject K n (Marked.base (F.word n z)) then false else T.yes n (F.word n z)

def front (K n : ℕ) (z : Bits) :=
  Frame.cost K n (Marked.base z) + total K (limbs n.size K)

theorem at_exit (big : M ≤ n.size) (ho : Odd n) (len : z.length = w n.size) :
    Runs T.guardCode (.inr (branch T.q (Frame.reject K n (Marked.base (F.word n z))))) []
      (stack (Frame.ready e d (limbs n.size K) n (Marked.base (F.word n z))) []) []
      (TwoTests.ticks (T.used n z) (T.ok n z)) := by
  unfold used ok branch
  split
  · exact .halt rfl
  next no => exact T.resume (T.run n z ⟨big,ho,len,Bool.eq_false_iff.mpr no⟩)

theorem run_frame (hk : 16384 ≤ K) (hm : 8*K ≤ M) (lenOk : Fits F M w)
    (big : M ≤ n.size) (ho : Odd n) (len : z.length = w n.size) :
    Runs T.packed (Frame.reader .sep) [] n.bits.reverse (Marked.base z).bits.reverse
      (TwoTests.ticks (front K n z + T.used n z) (T.ok n z)) := by
  obtain ⟨lo,hi⟩ := lenOk _ big
  rw [← len] at lo hi
  have hx := (Marked.interval (F.word n z)).2
  rw [F.len n z lo] at hx
  have h := pass F lo hk (hm.trans big) ho (hx.trans_le (Nat.lt_size.mp hi)) (T.at_exit big ho len)
  have frame := Frame.load e d T.change (.inl (launch K)) (by omega) h
  rw [Frame.timed_ticks,Frame.timed_ticks,← add_assoc] at frame
  exact frame

end Engine
end BitRace.Focus

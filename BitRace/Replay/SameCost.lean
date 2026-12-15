import BitRace.Replay.SameTrap
import BitRace.Replay.LogBalance

/-! 短字从整数带、改写与真实五轨装载走到提取分支。所有费用按同一条完整叶计算。 -/

namespace BitRace.Frame.Factor.Half.SameWord
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Dispatch ShortOrder ShortOrder.Prefix.Reuse Marked.MontGuard
open PlusTrace.Solo.MarkedWord

variable {K M n p q r : ℕ} {z : Bits} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K}

variable {P : Focus.Pattern K 3} {hk : 3+3 ≤ K}
open StackSaving SquarePart.EndSign
variable {w s i X m : ℕ}

variable (B : Branch e d P hk M S) (large : 16384 ≤ K) (big : 8*K ≤ M)

open Focus.Sample

def machine := B.engine large big Nat.prime_three (by decide)

def charge (n : ℕ) (z : Bits) := common 3 K n.size + (price K n 3+B.steps n z)

theorem start (impl : Implements B) (h : Hard P hk M n z) :
    Runs (machine B large big).L (machine B large big).q []
      (stack (Frame.ready e d (limbs n.size K) n (Marked.base z)) []) []
      (TwoTests.ticks (price K n 3+B.steps n z) false) := by
  have g := (machine B large big).run n z h.live
  change Runs _ _ [] (stack (Frame.ready _ _ _ n (Marked.base (Focus.replace P n z))) []) []
    (TwoTests.ticks (price K n 3+B.steps n (Focus.replace P n z)) (B.yes n (Focus.replace P n z))) at g
  rwa [h.fixed,rejects B impl h] at g

theorem cap (large : 16384 ≤ K) (big : 8*K ≤ M) (P : Focus.Pattern K 3) (hk : 6 ≤ K) :
    Focus.Fits (Focus.set hk P) M (Focus.Sample.width 3) :=
  fits (by decide) (by decide) (by omega) (show 3≤18 by decide)

noncomputable def runner :=
  plan (machine B large big) large big (cap large big P hk)

theorem timed (impl : Implements B) (h : Hard P hk M n z) :
    let P' := runner B large big
    z ∈ (P'.tree n).leaves ∧ (P'.tree n).time z = charge B n z ∧
      (P'.tree n).accept z = false := by
  have g := schedule (machine B large big) large big (cap large big P hk)
  refine ⟨(g.leaf n z).mpr h.live.2.2.1, (g.exit h.live).trans ?_,
    (g.accepts n z h.live.2.2.1).trans ?_⟩
  · change _ + (price K n 3+B.steps n (Focus.replace P n z)) = _
    rw [h.fixed]
    rfl
  · apply Bool.eq_false_iff.mpr
    intro yes
    have t := ((machine B large big).yes_iff h.live.1 h.live.2.2.1).mp yes
    change _ ∧ B.yes n (Focus.replace P n z) = true at t
    rw [h.fixed,rejects B impl h] at t
    exact Bool.false_ne_true t.2

theorem bound {c : ℕ} (h : Hard P hk M n z) (due : B.Allow (fee 3) n c) :
    charge B n z+1 ≤ CM.V n.size+c := by
  have eq : (Focus.set hk P).word n z=z := h.fixed
  have hl := due z h.live
  rwa [eq] at hl

end BitRace.Frame.Factor.Half.SameWord

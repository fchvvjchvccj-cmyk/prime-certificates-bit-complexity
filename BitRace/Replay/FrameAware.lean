import BitRace.Replay.FrameTags
import BitRace.Replay.TripleJob

/-! 把需要模 120 与截断三进深度的后继封装成原始 Dispatch.Job。
    这里完全保留已固定的前端，额外计费一次读帧。 -/

namespace BitRace.Frame.Watch

open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont Replay
open Marked.MontGuard Dispatch

variable {K B M : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

structure Aware (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) (M B : ℕ) (S : Type) where
  L : S → Cmd S
  go : Fields → S
  yes : ℕ → Bits → Bool
  steps : ℕ → Bits → ℕ
  run : ∀ n z, reached K M n z → Runs L (go (fields B n)) []
    (stack (ready e d (limbs n.size K) n (Marked.base z)) []) []
    (TwoTests.ticks (steps n z) (yes n z))

namespace Aware

abbrev Addr (K B : ℕ) (S : Type) := Sweep.PC (Info (wheel B)) (wide K) ⊕ S

variable (A : Aware e d M B S)

def job (hk : 16384 ≤ K) (hm : 8*K ≤ M) : Job e d M (Addr K B S) where
  L := table (act (plain (readMod (wheel B) e d))) (exit (fun r => A.go (fields B r))) A.L
  q := .inl (.enter false (init (wheel B)))
  yes := A.yes
  steps n z := Sweep.cost (wide K) (limbs n.size K) + A.steps n z
  run := by
    intro n z live
    have hv := Marked.MontGuard.fits hk (hm.trans live.1)
    have hn : n < (2^K)^limbs n.size K := by have := live.2.1.pos;omega
    have trace := frame (B := B) A.go hn (A.run _ _ live)
    rw [Frame.timed_ticks] at trace
    exact trace

theorem actual (hk : 16384 ≤ K) (hm : 8*K ≤ M) (n : ℕ) (z : Bits) :
    (A.job hk hm).steps n z =
      (20*K+8)*limbs n.size K+4+A.steps n z := by
  change Sweep.cost (wide K) (limbs n.size K) + _ = _
  rw [price]

theorem block {e : Lane 16384 ≃ Column (MulDigit.width 16384)} {d : Mont.Ext 16384}
    [Fintype S] (A : Aware e d M B S) (hm : 131072 ≤ M)
    (ok : ∀ n z, reached 16384 M n z → A.yes n z = true → n.Prime)
    (cover : ∀ p z, Nat.Prime p → reached 16384 M p z → great 16384 p z → A.yes p z = true)
    (time : ∀ n z, reached 16384 M n z → 23*(26*n.size+A.steps n z) ≤ 15*n.size^2) :
    D3.Frozen := by
  apply Job.block_triples (A.job le_rfl hm) hm cover ok
  intro n z live
  have pl := linear (K := 16384) le_rfl (hm.trans live.1)
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right pl _)).trans (time _ _ live)

end Aware
end BitRace.Frame.Watch

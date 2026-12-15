import BitRace.Replay.HalfFrame
import BitRace.Replay.SquareRate

/-! 把提取、比较和复位打包成真实后继。命中分支须从帧中取得 v、T 和标记字，
    漏过分支可接任意原后继。两边的实际运行仍须另证。 -/

namespace BitRace.Frame.Factor.Half
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x n t X q j k v i z : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K} {S : Type} {D A : Digit K}

open Dispatch ShortOrder ShortOrder.Prefix.Reuse Marked.MontGuard

variable {M : ℕ} {z : Bits}

/-- 只对恢复后的实际入口提出后置条件，不提供免费整数或分解证书。 -/
structure Backend (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) (M q : ℕ)
    (S : Type) where
  L : S → Cmd S
  go : Bool → S
  yes : ℕ → Bits → Bool
  steps : ℕ → Bits → ℕ
  run : ∀ n z, reached K M n z → Runs L (go (decide (rest n q<root n q))) []
    (stack (output e d (limbs n.size K) n (Marked.base z) q) []) []
    (TwoTests.ticks (steps n z) (yes n z))

namespace Backend

variable (B : Backend e d M q S)

theorem large (hk : 16384 ≤ K) (hm : 8*K ≤ M) (live : reached K M n z) : 1<n := by
  by_contra! lo
  have := (Nat.size_le_size lo).trans Nat.size_one.le
  have := live.1
  omega

def job (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hq : q.Prime) (small : q ≤ 2^64) :
    Job e d M (Addr K S) where
  L := program e d q B.go B.L
  q := entry K q S
  yes := B.yes
  steps n z := price K n q + B.steps n z
  run := by
    intro n z live
    have trace := frame B.go hk (hm.trans live.1) hq small live.2.1 (large hk hm live) (B.run _ _ live)
    rw [Frame.timed_ticks] at trace
    exact trace

def Tests : Prop := ∀ n z, reached K M n z → rest n q < root n q →
  B.yes n z = SquarePart.probe n (current K n z) (root n q) (rest n q)

def OtherSafe : Prop := ∀ n z, reached K M n z → root n q ≤ rest n q → B.yes n z = true → n.Prime

def OtherCovers : Prop := ∀ p z, Nat.Prime p → reached K M p z → root p q ≤ rest p q →
  great K p z → B.yes p z = true

theorem safe (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hq : q.Prime) (small : q ≤ 2^64)
    (impl : B.Tests) (other : B.OtherSafe) : (B.job hk hm hq small).Safe := by
  intro n z live yes
  change B.yes n z = true at yes
  rcases lt_or_ge (rest n q) (root n q) with lt|ge
  · have hn := large hk hm live
    rw [impl n z live lt] at yes
    exact SquarePart.sound hq hn (square hq hn).1 lt yes
  · exact other n z live ge yes

theorem covers (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hq : q.Prime) (small : q ≤ 2^64)
    (impl : B.Tests) (other : B.OtherCovers) : (B.job hk hm hq small).CoversThree := by
  intro p z hp live good
  change B.yes p z = true
  rcases lt_or_ge (rest p q) (root p q) with lt|ge
  · have h : SquarePart.Fits p q (count p q/2) (rest p q) :=
      ⟨hq,hp.one_lt,(square hq hp.one_lt).1,lt⟩
    rw [impl p z live lt]
    exact (SquarePart.cover hp h (by have := live.1;omega) live.1 live.2.2.1 good).2
  · exact other p z hp live ge good

/-- 给两种后继统一预留 13/20，上游的提取和比较用不到剩余的 1/460。 -/
theorem block {e : Lane 16384 ≃ Column (MulDigit.width 16384)}
    {d : Mont.Ext 16384} [Fintype S] (B : Backend e d M q S) (hm : 131072 ≤ M)
    (hq : q.Prime) (small : q ≤ 2^64) (impl : B.Tests)
    (other : B.OtherSafe) (cover : B.OtherCovers)
    (time : ∀ n z, reached 16384 M n z → 20 * B.steps n z ≤ 13*n.size^2) :
    D3.Frozen := by
  apply Job.block_triples (B.job le_rfl hm hq small) hm
    (B.covers le_rfl hm hq small impl cover) (B.safe le_rfl hm hq small impl other)
  intro n z live
  change 23*(price 16384 n q+B.steps n z) ≤ 15*n.size^2
  have := bound (K := 16384) le_rfl (hm.trans live.1) hq small (large le_rfl hm live)
  have := time n z live
  omega

end Backend
end BitRace.Frame.Factor.Half

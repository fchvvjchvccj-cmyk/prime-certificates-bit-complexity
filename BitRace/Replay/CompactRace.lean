import BitRace.Replay.CompactHalf

/-! 三位改写与显式抽样程序。只在无法取得足够大的成对素数幂时要求备用分支给出逐素数成功质量。 -/

namespace BitRace.Frame.Factor.Half.Compact
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Dispatch ShortOrder ShortOrder.Prefix.Reuse Marked.MontGuard
open PlusTrace.Solo.MarkedWord

variable {K M n p q r : ℕ} {z : Bits} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K}

variable {P : Focus.Pattern K 3} {hk : 3+3 ≤ K}
  (B : Compact e d (Focus.set hk P) M q (Focus.Sample.width 3) S)
  (large : 16384 ≤ K) (big : 8*K ≤ M) (hq : q.Prime) (small : q ≤ 2^64)

theorem trial_rate (impl : B.Tests) (hp : p.Prime) (hb : M ≤ p.size)
    (lt : rest p q<root p q) :
    (B.engine large big hq small).Good p (8*p.size) := by
  have high : 131072 ≤ p.size := by omega
  have wide : 3 ≤ Focus.Sample.width 3 p.size := by
    have := (Focus.Sample.logarithm high).1
    unfold Focus.Sample.width Focus.Sample.amount
    nlinarith
  simpa only [show 2*p.size*2^2=8*p.size by ring] using
    good large big hq small B impl hp hb lt (grid high) wide (by decide : 2+3≤5)

theorem frozen [Fintype S] {a c : ℕ} (impl : B.Tests) (other : B.OtherSafe)
    (backup : ∀ p : ℕ, p.Prime → M ≤ p.size → root p q ≤ rest p q →
      (B.engine large big hq small).Good p (2*p.size))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Allow (Focus.Sample.fee 3) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Allow (Focus.Sample.fee 3) n c) :
    D3.Frozen := by
  apply Focus.Sample.frozen (B.engine large big hq small) (by decide) (by decide)
    (by exact show 3≤18 by decide) large big (B.safe large big hq small impl other) _ e2 e3
  intro p hp hb
  rcases lt_or_ge (rest p q) (root p q) with l|g
  · intro D len fail
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2*p.size ≤ 8*p.size))
      (B.trial_rate large big hq small impl hp hb l D len fail)
  · exact backup _ hp hb g

end BitRace.Frame.Factor.Half.Compact

import BitRace.Replay.GridRate
import BitRace.Replay.HalfJob

/-! 复用无证书三幂及其他固定素数的提取帧。后继仅需实现真正送达的短字，不借用原长字前筛的可达性。 -/

namespace BitRace.Frame.Factor.Half
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Dispatch ShortOrder ShortOrder.Prefix.Reuse Marked.MontGuard
open PlusTrace.Solo.MarkedWord

variable {K M n p q r : ℕ} {z : Bits} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K} {F : Focus.Rewrite K} {w : ℕ → ℕ}

structure Compact (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (F : Focus.Rewrite K) (M q : ℕ) (w : ℕ → ℕ) (S : Type) where
  L : S → Cmd S
  go : Bool → S
  yes : ℕ → Bits → Bool
  steps : ℕ → Bits → ℕ
  run : ∀ n z, Focus.live F M w n z →
    Runs L (go (decide (rest n q<root n q))) []
      (stack (output e d (limbs n.size K) n (Marked.base (F.word n z)) q) []) []
      (TwoTests.ticks (steps n (F.word n z)) (yes n (F.word n z)))

namespace Compact
variable (B : Compact e d F M q w S) (large : 16384 ≤ K) (big : 8*K ≤ M)
    (hq : q.Prime) (small : q ≤ 2^64)

theorem more (large : 16384 ≤ K) (big : 8*K ≤ M) (path : Focus.live F M w n z) : 1<n := by
  by_contra! lo
  have := (Nat.size_le_size lo).trans Nat.size_one.le
  have := path.1
  omega

def engine : Focus.Engine e d F M w (Addr K S) where
  L := program e d q B.go B.L
  q := entry K q S
  yes := B.yes
  steps n z := price K n q+B.steps n z
  run := by
    intro n z path
    have trace := frame B.go large (big.trans path.1) hq small path.2.1
      (more large big path) (B.run _ _ path)
    rw [Frame.timed_ticks] at trace
    exact trace

def Tests : Prop := ∀ n z, Focus.live F M w n z → rest n q<root n q →
    B.yes n (F.word n z) = SquarePart.probe n (current K n (F.word n z)) (root n q) (rest n q)

def OtherSafe : Prop := ∀ n z, Focus.live F M w n z → root n q ≤ rest n q →
    B.yes n (F.word n z) = true → n.Prime

theorem safe (impl : B.Tests) (other : B.OtherSafe) :
    (B.engine large big hq small).Safe := by
  intro n z path yes
  change B.yes n (F.word n z) = true at yes
  rcases lt_or_ge (rest n q) (root n q) with lt|ge
  · have hn := more large big path
    rw [impl n z path lt] at yes
    exact SquarePart.sound hq hn (square hq hn).1 lt yes
  · exact other n z path ge yes

def Allow (fee : ℕ → ℕ) (n c : ℕ) :=
  ∀ z, Focus.live F M w n z →
    fee n.size + Focus.Engine.pack K n.size (w n.size) +
      (price K n q+B.steps n (F.word n z)) + 1 ≤ CM.V n.size+c

theorem due (fee : ℕ → ℕ) (n c : ℕ) :
    (B.engine large big hq small).Due fee n c ↔ B.Allow fee n c := Iff.rfl

variable {P : Focus.Pattern K 3} {hk : 3+3 ≤ K}
  (G : Compact e d (Focus.set hk P) M q w S)

theorem good {s : ℕ} (impl : G.Tests) (hp : p.Prime) (hb : M ≤ p.size)
    (lt : rest p q<root p q) (qual : Enough p.size (w p.size) r)
    (wide : 3 ≤ w p.size) (free : s+3 ≤ r) :
    (G.engine large big hq small).Good p (2*p.size*2^s) := by
  have g : SquarePart.Fits p q (count p q/2) (rest p q) :=
    ⟨hq,hp.one_lt,(square hq hp.one_lt).1,lt⟩
  have data := half_data g
  have hard : 131072 ≤ p.size := by omega
  apply compact _ hp hard hb data.1 data.2 _ qual wide free
  intro z path hit
  have len : (Focus.replace P p z).length = w p.size := by
    rw [Focus.replace,List.length_append,(P _).property,List.length_drop,path.2.2.1];omega
  obtain ⟨lo,up⟩ := SquarePart.Tiny.clean hp hard qual.1 len K
  rw [half_eq g lo up] at hit
  exact (impl p z path lt).trans hit

end Compact

end BitRace.Frame.Factor.Half

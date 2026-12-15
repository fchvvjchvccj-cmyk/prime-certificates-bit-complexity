import BitRace.Replay.HalfBill
import BitRace.Replay.OctantLink

/-! 在原标记字、同一前筛和同一个目标函数下，只对选中且到达的实际帧
    要求后继执行。此处不假设其他七类的后继也能运行。 -/

namespace BitRace.Frame.Factor.Half
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Dispatch ShortOrder ShortOrder.Prefix.Reuse Marked.MontGuard

variable {K M n p q : ℕ} {z : Bits} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {hk : 6 ≤ K} {f : Octant.Target K}

structure Selected (e : Lane K ≃ Column (MulDigit.width K)) (hk : 6 ≤ K)
    (f : Octant.Target K) (M q : ℕ) (S : Type) where
  L : S → Cmd S
  go : Bool → S
  yes : ℕ → Bits → Bool
  steps : ℕ → Bits → ℕ
  run : ∀ n z, reached K M n z → Octant.pick f n z = true →
    Runs L (go (decide (rest n q<root n q))) []
      (stack (output e (Octant.codec e hk f) (limbs n.size K) n (Marked.base z) q) []) []
      (TwoTests.ticks (steps n z) (yes n z))

def selected (B : Backend e (Octant.codec e hk f) M q S) : Selected e hk f M q S where
  L := B.L
  go := B.go
  yes := B.yes
  steps := B.steps
  run n z live _ := B.run n z live

namespace Selected

variable (B : Selected e hk f M q S) (large : 16384 ≤ K) (big : 8*K ≤ M)
    (hq : q.Prime) (small : q ≤ 2^64)

noncomputable def trial : Octant.Trial e hk f M (Addr K S) where
  L := program e (Octant.codec e hk f) q B.go B.L
  q := entry K q S
  yes := B.yes
  steps n z := price K n q + B.steps n z
  run := by
    intro n z live hit
    have trace := frame B.go large (big.trans live.1) hq small live.2.1
      (Backend.large large big live) (B.run _ _ live hit)
    rw [Frame.timed_ticks] at trace
    exact trace

theorem due (n c : ℕ) :
    (B.trial large big hq small).Due n c ↔
      ∀ z, reached K M n z → Eighth.keep (f (digit K n)) z = true →
        fixed K n.size + (price K n q+B.steps n z) + 9 ≤ CM.V n.size+c+WordScan.width n.size := by
  simp only [Octant.Trial.Due,Eighth.OctantLink.selection,trial]

def Tests : Prop := ∀ n z, reached K M n z → Octant.pick f n z = true → rest n q < root n q →
  B.yes n z = SquarePart.probe n (current K n z) (root n q) (rest n q)

theorem safe (impl : B.Tests)
    (other : ∀ n z, reached K M n z → Octant.pick f n z = true →
      root n q ≤ rest n q → B.yes n z = true → n.Prime) :
    (B.trial large big hq small).Safe := by
  intro n z live pick yes
  change B.yes n z = true at yes
  rcases lt_or_ge (rest n q) (root n q) with lt|ge
  · have hn := Backend.large large big live
    rw [impl n z live pick lt] at yes
    exact SquarePart.sound hq hn (square hq hn).1 lt yes
  · exact other n z live pick ge yes

theorem risk (impl : B.Tests) (hp : p.Prime) (hb : M ≤ p.size)
    (enter : rest p q < root p q) : (B.trial large big hq small).Risk p (2*p.size) := by
  have good : SquarePart.Fits p q (count p q/2) (rest p q) :=
    ⟨hq,hp.one_lt,(square hq hp.one_lt).1,enter⟩
  intro D len pick bad
  have low : ∀ z ∈ D, orderOf ((Marked.base z : ZMod p)*scale K p) ≤ 2^Triples.target p.size 4 := by
    intro z hz
    by_contra! high
    obtain ⟨live,win⟩ := SquarePart.cover hp good (by omega) hb (len _ hz) (K := K) high
    exact bad z hz ⟨live,(impl p z live (pick z hz) enter).trans win⟩
  have bound := Triples.rate_quarter hp (by omega)
    (scale K p) (scale_ne hp (by omega) K) D len low
  exact bound

end Selected
end BitRace.Frame.Factor.Half

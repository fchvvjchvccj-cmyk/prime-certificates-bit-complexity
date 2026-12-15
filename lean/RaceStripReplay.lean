import RaceStripLog

/-! 复用第六轮的真实分流表和一位重放树。后端的计时必须覆盖
    动态三进深度、余类排除以及所有回退工作。 -/
namespace BitRace.PlusTrace.EuclidStrip
open Replay Replay.TwoTests

def adapt {S : Type} (M : S → Cmd S) (q : S) (W : ℕ → ℕ)
    (run : ∀ n : ℕ, Batch.Gate.direct n=none →
      Runs M q [] n.bits.reverse [] (ticks (W n) (decideAll n))) :
    Batch.Gate.Core S where
  code := M
  entry := q
  work := W
  trace n h := by rw [← same,← decision];exact run n h

theorem unchanged {n : ℕ} (h : n%72=43) :
    decideAll n = !Cross.Free.sieve n 4 ((n+1)/4) (Cross.width 2 ((n+1)/4) 3) := by
  have hb : 1 ≤ n.size := by
    have : 0 < n.size := Nat.lt_size.mpr (by omega)
    omega
  have hs : Route.ones (((n+1)/4)-1).bits = 0 := by
    let a := (n+1)/8
    have he : (n+1)/4-1=Nat.bit false a := by rw [Nat.bit_val];simp;unfold a;omega
    rw [he,Nat.bits_append_bit _ _ (by simp;unfold a;omega)]
    rfl
  simp [decideAll,early,Cross.firstOnly h hb,show n%4=3 by omega,hs,EuclidStrip.applyRoot,
    Cross.Free.basic,show 0<n by omega,show 2^2=(4:ℕ) by decide]

theorem missed {S : Type} (B : Batch.Gate.Core S) {n : ℕ} (h : n%72=43)
    (hb : 64<n.size)
    (paid : Fin (Cross.width 2 ((n+1)/4) 3-1) ↪ Fin (B.work n)) (d : Bool) (z : Bits) :
    CM.V n.size < (B.tree n).time (d::z)+1 ∧
    CM.U n.size < (B.tree n).cost [d] := by
  have hd : Batch.Gate.direct n=none := by
    simp [Batch.Gate.direct,show ¬n<4 by omega,show n%2≠0 by omega,show n%3≠0 by omega]
  have hl := Cross.wide hb (by omega : n+1=4*((n+1)/4))
  obtain ⟨hv,hu⟩ := Cross.paidOver hb hl _ paid
  rw [(B.full n d z).1,(B.full n d z).2,Batch.Gate.Core.spent,hd,ite_eq_left rfl]
  omega

end BitRace.PlusTrace.EuclidStrip

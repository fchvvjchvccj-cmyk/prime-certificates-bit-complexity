import RaceInlinePrice
import RaceJointCoin

/-! 在原来的联合证书位置按因子表选择简化判据。两种返回值都与旧提案相同，
    不改变种子命中集合。新引擎的时限和漏筛回退条件仍需证明。 -/
namespace BitRace.OrbitEnd.Inline
open PowerClass EF.Criterion Replay.Composite.Ternary

def select (w : Joint.Cert) (n : ℕ) :=
  if 6 ∣ w.F ∧ w.U.dedup=[2,3] then fast w n else run w n

theorem same (w : Joint.Cert) (n : ℕ) : select w n=w.run n := by
  rw [select]
  split
  next h => rw [fastEq w n h.1 h.2,runEq]
  next => exact runEq _ _

theorem grid (w : Joint.Cert) (n : ℕ) (G S : Finset ℕ) :
    ((G ×ˢ S).filter fun z => select (Joint.issue w n z.1 z.2) n) =
    ((G ×ˢ S).filter fun z => (Joint.issue w n z.1 z.2).run n) := by
  simp only [same]

theorem sample : ((Joint.G ×ˢ Joint.S).filter fun z =>
    select (Joint.issue Joint.blank Joint.exampleN z.1 z.2) Joint.exampleN).card=12 := by
  rw [grid];exact Joint.jointHits.2

variable {K M : ℕ} {S Q : Type}
  {e : MulDigit.Lane K ≃ Sweep.Column (MulDigit.width K)} {w : Mont.Ext K}
  (T : Focus.Engine e w (Brief.keep K) M (Focus.Sample.width 0) S)

def Routes (a : ℕ → Bits → Joint.Cert) (old : ℕ → Bits → Credit.Proposal)
    (back : ℕ → Bits → Bool) :=
  ∀ n z, Focus.live (Brief.keep K) M (Focus.Sample.width 0) n z →
    T.yes n z=(select (a n z) n || (old n z).run n || back n z) ∧
    (select (a n z) n=false → (old n z).Valid n ∧
      ((old n z).run n=false → (back n z=true ↔ n.Prime)))

variable {a : ℕ → Bits → Joint.Cert} {old : ℕ → Bits → Credit.Proposal} {back : ℕ → Bits → Bool}

theorem routes (h : Routes T a old back) : Joint.Routes T a old back := by
  simpa only [Routes,Joint.Routes,same] using h

theorem answer (big : 65≤M) (h : Routes T a old back) : Shift.Answer T :=
  Joint.answer T big (routes T h)

theorem solve (D : Focus.Scout e w M Q) (hk : 16384≤K) (hm : 8*K≤M)
    [Fintype S] [Fintype Q] (h : Routes T a old back)
    (limit : ∀ p : ℕ, p.Prime → M≤p.size → Brief.Cap T p (Coin.cap p.size))
    (fallback : Coin.Fallback D T) : D3.Frozen :=
  Joint.solve T D hk hm (routes T h) limit fallback

end BitRace.OrbitEnd.Inline

import RaceJointCapped
import RaceCreditCoin

/-! 同一真实引擎可先试联合证书，未命中时仍由旧提案和最终回退处理。 -/
namespace BitRace.OrbitEnd.Joint
open PowerClass EF.Criterion Replay.Composite.Ternary

variable {K M : ℕ} {S Q : Type}
  {e : MulDigit.Lane K ≃ Sweep.Column (MulDigit.width K)} {w : Mont.Ext K}
  (T : Focus.Engine e w (Brief.keep K) M (Focus.Sample.width 0) S)

def Routes (a : ℕ → Bits → Cert) (old : ℕ → Bits → Credit.Proposal)
    (back : ℕ → Bits → Bool) :=
  ∀ n z, Focus.live (Brief.keep K) M (Focus.Sample.width 0) n z →
    T.yes n z=((a n z).run n || (old n z).run n || back n z) ∧
    ((a n z).run n=false → (old n z).Valid n ∧
      ((old n z).run n=false → (back n z=true ↔ n.Prime)))

variable {a : ℕ → Bits → Cert} {old : ℕ → Bits → Credit.Proposal} {back : ℕ → Bits → Bool}

theorem answer (big : 65≤M) (h : Routes T a old back) : Shift.Answer T := by
  intro n z live
  obtain ⟨route,fail⟩ := h n z live
  rw [route,Shift.exactness (big.trans live.1)]
  cases he : (a n z).run n with
  | true => simp [Cert.sound he]
  | false =>
    obtain ⟨v,b⟩ := fail he
    cases hv : (old n z).run n with
    | true => simp [Credit.Proposal.sound v hv]
    | false => simpa using b hv

theorem solve (D : Focus.Scout e w M Q) (hk : 16384≤K) (hm : 8*K≤M)
    [Fintype S] [Fintype Q] (h : Routes T a old back)
    (limit : ∀ p : ℕ, p.Prime → M≤p.size → Brief.Cap T p (Coin.cap p.size))
    (fallback : Coin.Fallback D T) : D3.Frozen :=
  Coin.solve D T hk hm (answer T (by omega) h) limit fallback

end BitRace.OrbitEnd.Joint

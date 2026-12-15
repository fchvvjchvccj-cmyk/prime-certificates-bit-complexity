import RaceCreditWindow
import BitRace.CoinRace

/-! 把局部核验、计数门槛及其余路径分别交给同一个引擎。
    若新出口未通过，不能仅凭这一点拒绝素数。 -/
namespace BitRace.OrbitEnd.Credit
open PowerClass EF.Criterion Replay.Composite.Ternary

inductive Proposal
  | lucas (q j x : ℕ) (I : List Item)
  | orbit (r : ℕ) (mods : List ℕ) (pre : Bool)

def Proposal.run (n : ℕ) : Proposal → Bool
  | .lucas q j x I => verify n q j x I
  | .orbit r mods pre => pre && gate n r mods

def Proposal.Valid (n : ℕ) : Proposal → Prop
  | .lucas .. => True
  | .orbit r mods pre => pre=true → ∀ h ∈ mods, usable n r h=true → h.Prime ∧ Restricts n h

theorem Proposal.sound {n : ℕ} {a : Proposal} (v : a.Valid n) (ok : a.run n=true) : n.Prime := by
  cases a with
  | lucas => exact Credit.sound ok
  | orbit r mods pre =>
    obtain ⟨hp,hg⟩ := (Bool.and_eq_true _ _).mp ok
    exact safe (v hp) hg

variable {K M : ℕ} {S Q : Type}
  {e : MulDigit.Lane K ≃ Sweep.Column (MulDigit.width K)} {w : Mont.Ext K}
  (T : Focus.Engine e w (Brief.keep K) M (Focus.Sample.width 0) S)

def Routes (a : ℕ → Bits → Proposal) (back : ℕ → Bits → Bool) :=
  ∀ n z, Focus.live (Brief.keep K) M (Focus.Sample.width 0) n z →
    (a n z).Valid n ∧ T.yes n z=((a n z).run n || back n z) ∧
    ((a n z).run n=false → (back n z=true ↔ n.Prime))

variable {a : ℕ → Bits → Proposal} {back : ℕ → Bits → Bool}

theorem answer (big : 65≤M) (h : Routes T a back) : Shift.Answer T := by
  intro n z live
  obtain ⟨v,route,fail⟩ := h n z live
  rw [route,Shift.exactness (big.trans live.1)]
  cases he : (a n z).run n with
  | false => simpa using fail he
  | true => simp [Proposal.sound v he]

theorem originalCap (b : ℕ) : budget b=Coin.cap b := rfl

theorem solve (D : Focus.Scout e w M Q) (hk : 16384≤K) (hm : 8*K≤M)
    [Fintype S] [Fintype Q] (h : Routes T a back)
    (limit : ∀ p : ℕ, p.Prime → M≤p.size → Brief.Cap T p (budget p.size))
    (fallback : Coin.Fallback D T) : D3.Frozen :=
  Coin.solve D T hk hm (answer T (by omega) h) limit fallback

#print axioms BitRace.OrbitEnd.Credit.originalPrice
#print axioms BitRace.OrbitEnd.Credit.packet
#print axioms BitRace.OrbitEnd.Credit.charge
#print axioms BitRace.OrbitEnd.Credit.Proposal.sound
#print axioms BitRace.OrbitEnd.Credit.answer
#print axioms BitRace.OrbitEnd.Credit.originalCap
#print axioms BitRace.OrbitEnd.Credit.solve

end BitRace.OrbitEnd.Credit

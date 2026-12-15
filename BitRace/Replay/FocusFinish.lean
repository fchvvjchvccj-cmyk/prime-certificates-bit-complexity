import BitRace.Replay.FocusOctant
import BitRace.Replay.TripleSpare
import BitRace.Replay.HalfTrial

/-! 只需选中的大阶字。原始低三位不影响判定，但读写和重试都收费。
    同一时限同时约束成功和失败，无需另给成功叶较短的上限。 -/

namespace BitRace.Octant.Trial

open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Dispatch Marked.MontGuard Focus Finset

variable {K M p n c : ℕ} {S : Type} {hk : 6 ≤ K}
    {e : Lane K ≃ Column (MulDigit.width K)} {f : Target K} {z : Bits}
    (T : Trial e hk f M S) (large : 16384 ≤ K) (big : 8*K ≤ M)


def FullDue (n c : ℕ) :=
  ∀ z, reached K M n z → pick f n z = true →
    fixed K n.size+T.steps n z+1 ≤ CM.V n.size+c+WordScan.width n.size

def Wins (p : ℕ) :=
  ∀ z, reached K M p z → pick f p z = true → great K p z → T.yes p z=true

theorem risk_wins (hp : p.Prime) (hb : 131072 ≤ p.size) (many : M ≤ p.size)
    (covers : T.Wins p) : T.Risk p (2*p.size*8) := by
  intro D len sel miss
  apply ShortOrder.Triples.spare_words (r := 3) hp (scale_ne hp (by omega) K) hb
    (by omega) len
  intro z hz
  by_contra! strong
  have live := great_reaches hp hb many (len z hz) strong
  exact miss z hz ⟨live,covers z live (sel _ hz) strong⟩

theorem focus_frozen [Fintype S] {a c : ℕ} (ok : T.Safe)
    (primes : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Risk p (2*p.size*8) ∧ T.FullDue p a)
    (comps : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.FullDue n c)
    (wide : 16384 ≤ K) (many : 8*K ≤ M) : D3.Frozen := by
  apply (T.focused wide many).original_frozen (a := a) (c := c)
    (T.focus_safe wide many ok) _ _ _ wide many
  · exact fun p hp hb => T.focus_good wide many hb (primes p hp hb).1
  · exact fun p hp hb => (T.focus_due wide many a).mpr (primes p hp hb).2
  · exact fun n hn hb => (T.focus_due wide many c).mpr (comps n hn hb)

theorem wins_frozen [Fintype S] {a c : ℕ} (ok : T.Safe)
    (primes : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Wins p ∧ T.FullDue p a)
    (comps : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.FullDue n c)
    (wide : 16384 ≤ K) (many : 8*K ≤ M) : D3.Frozen :=
  T.focus_frozen ok (fun p hp hb =>
    ⟨T.risk_wins hp (by omega) hb (primes p hp hb).1,(primes p hp hb).2⟩) comps wide many

end BitRace.Octant.Trial

namespace BitRace.Frame.Factor.Half.Selected
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Dispatch ShortOrder

variable {K M p q : ℕ} {S : Type} {hk : 6 ≤ K}
    {e : Lane K ≃ Column (MulDigit.width K)} {f : Octant.Target K}
    (B : Selected e hk f M q S) (large : 16384 ≤ K) (big : 8*K ≤ M)
    (hq : q.Prime) (small : q ≤ 2^64)

theorem wins (impl : B.Tests) (hp : p.Prime) (hb : M ≤ p.size)
    (enter : rest p q < root p q) : (B.trial large big hq small).Wins p := by
  have good : SquarePart.Fits p q (count p q/2) (rest p q) :=
    ⟨hq,hp.one_lt,(square hq hp.one_lt).1,enter⟩
  intro z live pick great
  exact (impl p z live pick enter).trans
    (SquarePart.cover hp good (by omega) hb live.2.2.1 great).2

theorem full_due (n c : ℕ) :
    (B.trial large big hq small).FullDue n c ↔
      ∀ z, reached K M n z → Eighth.keep (f (digit K n)) z = true →
        fixed K n.size + (price K n q+B.steps n z) + 1 ≤ CM.V n.size+c+WordScan.width n.size := by
  simp only [Octant.Trial.FullDue,Eighth.OctantLink.selection,trial]

end BitRace.Frame.Factor.Half.Selected

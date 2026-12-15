import tools.e0a.JoinBudget
import tools.e0a.LucasFocus
import BitRace.Replay.EndBill

/-! 本轮合流时限。全段收费须由实际平方调度给出，不能从判据的指数大小单独推出时钟。 -/

namespace BitRace.Focus.Link
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep Replay
open Marked.MontGuard ShortOrder ShortOrder.Prefix.Reuse
open Frame.Factor.Half Frame.Factor.Half.SameWord
open Replay.Composite Replay.Composite.DuoStop.Growing
variable {M n p m W K w r s b h : ℕ} {z : Bits}

open Early
open SingleLate.Wheel
variable {S : Type} {e : Lane 16384 ≃ Column (MulDigit.width 16384)} {d : Mont.Ext 16384}
    {P : Pattern 16384 3} {hk : 6 ≤ 16384} (hm : 131072 ≤ M) (B : Branch e d P hk M S)

open ShortOrder.SquarePart ShortOrder.SquarePart.EndSign

theorem no_room {H c : ℕ} {ls : List ℕ} (st : Stress M W n p m)
    (impl : Implements B) (hit : Hard P hk M n z) (hc : c ≤ n.size)
    (cache : 2*H ≤ limbs n.size 16384)
    (bits : left (rest n 3) (root n 3) < 2^(ls.sum+1) ∨ root n 3/3 < 2^(ls.sum+1))
    (paid : Cost.cache 16384 H (limbs n.size 16384) ls ≤ B.steps n z) :
    let R := (GapScan.plan hm B).tree n
    R.accept z=false ∧ CM.V n.size+c < R.time z+1 := by
  have h := GapScan.arrives hm B st impl hit
  have fit : SquarePart.Fits n 3 (count n 3/2) (rest n 3) :=
    ⟨Nat.prime_three,st.trap.large,(square Nat.prime_three st.trap.large).1,hit.fit⟩
  have lim := Cost.separate le_rfl st.trap.big cache fit st.trap.odd bits hc
  refine ⟨h.2.2,?_⟩
  rw [h.2.1,SameWord.charge]
  omega

open LucasSweep in
theorem window (L : ℕ) :
    (158331456+2064460+L+LucasCache.total 16384 4 9 L+1 < 11453802336 ↔ L ≤ 2552) ∧
    (158331456+2064460+L+LucasCache.total 16384 3 9 L+1 < 11453802336 ↔ L ≤ 2127) ∧
    (158331456+2064460+5767141+L+LucasCache.total 16384 4 9 L+1 < 11453802336 ↔ L ≤ 2551) ∧
    (158331456+2064460+5767141+L+LucasCache.total 16384 3 9 L+1 < 11453802336 ↔ L ≤ 2126) := by
  rcases Nat.even_or_odd L with ⟨j,rfl⟩ | ⟨j,rfl⟩
  all_goals
    simp only [LucasCache.total_eq]
    norm_num
    omega

theorem fees : Sample.common 3 16384 (2^17)=158331456 ∧
    LucasFocus.outward 9+LucasFocus.inward 9=2064460 ∧
    Stride.bill 131072 3=5767141 ∧ CM.V 131072=11453802336 := by
  obtain ⟨a,b,_,c⟩ := LucasFocus.prices
  exact ⟨Sample.at_boundary,by rw [a,b],Stride.large_samples.2.2,c⟩

end BitRace.Focus.Link

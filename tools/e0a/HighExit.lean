import HighAnchor
import HighNine

/-! 把同一输入上的实际漏筛、精确局部分数及单个主素数幂的缺口合并。 -/
namespace BitRace.OrbitEnd.Credit.High.Table
open Replay Replay.Composite ShapeTest.Power EF.Criterion.Sweep DuoGate

variable {q k d : ℕ} {L : List Packet}

theorem limit (hd : 0<d) (ok : Good N d L) : total L ≤ 36+78*(d-1) := by
  by_cases small : d≤12
  · have t := (range hd small).2.2 L ok
    have e : top d ≤ 36+78*(d-1) := by
      interval_cases d <;> decide
    exact t.trans e
  have h := factorBound (by decide +kernel : 2 ≤ N) hd sharp.2.1 counter.1 ok
  rw [pow_mul] at h
  have hi := h.trans_le (Nat.pow_le_pow_left (by decide : modulus^3 ≤ 2^74) d)
  rw [←pow_mul] at hi
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hi
  omega

theorem deficit (hd : 0<d) (hq : q.Prime) (dv : q^k ∣ N-1) (ok : Good N d L) :
    total (seed (q^k)::L) + 11593 + 150749*(d-1) ≤ N.size*d := by
  have a := seedBound hq dv
  have b := limit hd ok
  change (seed (q^k)).points + total L + 11593 + 150749*(d-1) ≤ (ones exponent).size*d
  rw [size_ones,show exponent=150827 by rfl]
  omega

theorem reached {S : Type} (J : Ternary.Tail S) :
    ∃ t, Runs (DuoGate.program J) (.inl .one) N.bits.tail [] []
      (timed t (Ternary.outcome J N false)) ∧ 4*(t+3) ≤ N.size^2 ∧
      ¬N.Prime ∧ Good N 1 (High.pair exponent) ∧ total (High.pair exponent)=36 ∧
      (∀ V, Good N 1 V → total V≤36) ∧
      ¬Index.Affordable N.size exponent ∧
      (∀ d q k V, 0<d → Nat.Prime q → q^k ∣ N-1 → Good N d V →
        total (seed (q^k)::V) + 11593 + 150749*(d-1) ≤ N.size*d) := by
  obtain ⟨t,run,price,ok,_,cost⟩ := High.exit J (by decide : 131072 ≤ exponent) miss 1
  have w : N.size=exponent := size_ones _
  refine ⟨t,run,by rwa [w],counter.2.1,ok,by decide,?_,by rwa [w],?_⟩
  · exact (range (by decide : 1≤1) (by decide)).2.2
  · exact fun _ _ _ _ => deficit

end BitRace.OrbitEnd.Credit.High.Table

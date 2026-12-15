import BitRace.Replay.FocusFrozen

/-! 原始长度的抽样机不变，改写和首列整理融合。逐字时间保留原公共前缀。 -/

namespace BitRace.Focus
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Dispatch Marked.MontGuard
variable {K n p M b : ℕ} {S : Type} {w : ℕ → ℕ} {F : Rewrite K} {z : Bits}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}


def baseFee (b : ℕ) := 2*b+2*WordScan.width b+6

theorem original (hk : 16384 ≤ K) (hm : 8*K ≤ M) (F : Rewrite K) :
    Fits F M WordScan.width := by
  intro b hb
  have := F.cap
  unfold WordScan.width
  omega

theorem lengths : Engine.Lengths WordScan.width :=
  fun b => ⟨WordScan.width_pos b,Nat.le_of_succ_le (WordScan.width_budget b)⟩

theorem paid (K b : ℕ) :
    baseFee b+Engine.pack K b (WordScan.width b)+WordScan.width b = fixed K b := by
  rw [← Engine.pack_eq,Frame.prefixFee,baseFee]
  omega

theorem rent (hk : 16384 ≤ K) (hm : 8*K ≤ M) :
    Engine.Fixed K M WordScan.width baseFee := by
  intro b hb
  have cap := tight hk (hm.trans hb)
  have eq := paid K b
  have hv := CM.two_sq_lt_three_V (by omega : 2048 ≤ b)
  have m := WordScan.width_small (by omega : 256 ≤ b)
  have h : 2048*b ≤ b^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  unfold baseFee at *
  constructor <;> omega

namespace Engine
variable (T : Engine e d F M WordScan.width S) (hk : 16384 ≤ K) (hm : 8*K ≤ M)

def core : Marked.Core (Addr K M S) where
  K := T.program
  q := .inl .boot
  work := T.work
  yes := T.answer
  run := T.run_core hk hm (original hk hm F)

theorem timed : T.Timed baseFee (T.core hk hm).plan := by
  refine ⟨(T.core hk hm).leaf,?_,fun n z len => ((T.core hk hm).spec n z len).2⟩
  intro n z len
  change ((T.core hk hm).tree n).time z = baseFee n.size+(T.core hk hm).work n z
  rw [((T.core hk hm).spec n z len).1,baseFee]
  omega

theorem old_clock (big : M ≤ n.size) (ho : Odd n) (len : z.length = WordScan.width n.size) :
    ((T.core hk hm).tree n).cost z = fixed K n.size + T.used n z := by
  rw [Tree.cost,((T.core hk hm).spec n z len).1]
  change 2*n.size+2*WordScan.width n.size+T.work n z+6+z.length=_
  rw [T.exact_work big ho len,len,← paid,baseFee]
  omega

theorem original_frozen [Fintype S] {a c : ℕ} (ok : T.Safe)
    (rate : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Good p (2*p.size))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due baseFee p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due baseFee n c)
    (large : 16384 ≤ K) (big : 8*K ≤ M) : D3.Frozen :=
  (T.timed large big).frozen (by omega) lengths (original large big F) (rent large big)
    ok rate e2 e3

end Engine
end BitRace.Focus

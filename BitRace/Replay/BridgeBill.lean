import BitRace.Replay.HalfBill
import LucasBridge

/-! 任意切段的跨平方合并计时。只对走过相应步骤的路径收费。
    可接普通乘法的实付下界，后者须由具体实现另行给出。 -/

namespace BitRace.ShortOrder.SquarePart.Cost

open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Dispatch Marked.MontGuard Replay
variable {n K N b T v m t s : ℕ} {ls : List ℕ}

def bill (K N : ℕ) (ls : List ℕ) := (ls.map (LucasBridge.total K N)).sum

theorem floor_segments (K N : ℕ) (ls : List ℕ) :
    6*ls.sum*K*N^2 ≤ bill K N ls := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  rw [bill,LucasBridge.segments_eq]
  calc
    _ = ls.sum*N*(12*K*N) := by ring
    _ ≤ (ls.sum*N+LucasBridge.padding N ls)*cost (LucasSweep.bits K) N := by
      apply Nat.mul_le_mul (by omega)
      unfold cost LucasSweep.bits
      nlinarith
    _ ≤ _ := Nat.le_add_right _ _

theorem cross_rate {r : ℕ} (fit : b ≤ K*N) (sized : r*K ≤ 6*(ls.sum+m))
    (extra : 6*m*K*N^2 ≤ s) (paid : bill K N ls+s ≤ t) :
    r*b^2 ≤ t := by
  calc
    _ ≤ r*(K*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit _)
    _ = r*K*(K*N^2) := by ring
    _ ≤ 6*(ls.sum+m)*(K*N^2) := Nat.mul_le_mul_right _ sized
    _ = 6*ls.sum*K*N^2 + 6*m*K*N^2 := by ring
    _ ≤ _ := (Nat.add_le_add (floor_segments K N ls) extra).trans paid

theorem cross_first (hk : 16384 ≤ K) (hb : 8*K ≤ n.size)
    (hn : 1<n) (eq : n-1=T^2*v) (bits : v*T < 2^(ls.sum+m+1))
    (extra : 6*m*K*(limbs n.size K)^2 ≤ s)
    (paid : bill K (limbs n.size K) ls+s ≤ t) :
    23*n.size^2 ≤ t := by
  have := first hn eq bits
  exact cross_rate (by have := (Marked.MontGuard.layout hk hb).2.1;omega) (by omega) extra paid

theorem cross_last (hk : 16384 ≤ K) (hb : 8*K ≤ n.size)
    (hn : 1<n) (eq : n-1=T^2*v) (small : v<T) (bits : T < 2^(ls.sum+m+1))
    (extra : 6*m*K*(limbs n.size K)^2 ≤ s)
    (paid : bill K (limbs n.size K) ls+s ≤ t) :
    15*n.size^2 ≤ t := by
  have := last hn eq small bits
  exact cross_rate (by have := (Marked.MontGuard.layout hk hb).2.1;omega) (by omega) extra paid

/-- 以下只列一段的可用空间，未扣装带、转帧、认证及其他判据。 -/
theorem connected_16384 (L : ℕ) :
    (LucasBridge.total 16384 9 L ≤ 27*131072^2/50 ↔ L ≤ 1164) ∧
    (LucasBridge.total 16384 9 L ≤ 53*131072^2/90 ↔ L ≤ 1270) ∧
    (166318246 + LucasBridge.total 16384 9 L + 1 ≤ 11453802336 + 49153 ↔ L ≤ 1417) := by
  rw [LucasBridge.total_eq]
  by_cases odd : L = 1165
  · subst L; norm_num
  norm_num
  omega

end BitRace.ShortOrder.SquarePart.Cost

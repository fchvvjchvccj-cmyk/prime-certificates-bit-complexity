import BitRace.Replay.BridgeBill
import LucasCache

/-! 固定驻留 H 列，真实分段收费。即使保持 H 列，在 N 至少为 2H
    以后，按普通二进制计算首投影或回验的平方费用仍足以超时。 -/

namespace BitRace.ShortOrder.SquarePart.Cost

open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Dispatch Marked.MontGuard Replay
variable {n K H N b T v m t s : ℕ} {ls : List ℕ}

def cache (K H N : ℕ) (ls : List ℕ) := (ls.map (LucasCache.total K H N)).sum

theorem cash (hs : 2*H ≤ N) (K : ℕ) (ls : List ℕ) :
    6*ls.sum*K*N^2 ≤ 2*cache K H N ls := by
  rw [cache,LucasCache.segments_eq]
  have h : 6*K*N ≤ cost (LucasSweep.bits K) (N-H) := by
    unfold cost LucasSweep.bits
    nlinarith [Nat.mul_le_mul_left K (show N ≤ 2*(N-H) by omega)]
  calc
    _ = ls.sum*N*(6*K*N) := by ring
    _ ≤ (ls.sum*N+LucasBridge.padding N ls)*cost (LucasSweep.bits K) (N-H) :=
      Nat.mul_le_mul (by omega) h
    _ ≤ _ := by omega

theorem eventual (hk : 16384 ≤ K) (hb : 8*K ≤ b) (hh : K*(2*H) ≤ b) :
    2*H ≤ limbs b K := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<K)
  exact hh.trans (by have := (Marked.MontGuard.layout hk hb).2.1;omega)

theorem cached_first (hk : 16384 ≤ K) (hb : 8*K ≤ n.size)
    (hh : 2*H ≤ limbs n.size K)
    (hn : 1<n) (eq : n-1=T^2*v) (bits : v*T < 2^(ls.sum+m+1))
    (extra : 3*m*K*(limbs n.size K)^2 ≤ s)
    (paid : cache K H (limbs n.size K) ls+s ≤ t) :
    23*n.size^2 ≤ 2*t := by
  have := first hn eq bits
  have low := (Marked.MontGuard.layout hk hb).2.1
  let N := limbs n.size K
  calc
    _ ≤ 23*(K*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold N;omega) _)
    _ = 23*K*(K*N^2) := by ring
    _ ≤ 6*(ls.sum+m)*(K*N^2) := Nat.mul_le_mul_right _ (by omega)
    _ = 6*ls.sum*K*N^2+2*(3*m*K*N^2) := by ring
    _ ≤ 2*cache K H N ls+2*s := Nat.add_le_add (cash hh _ _) (Nat.mul_le_mul_left _ extra)
    _ ≤ _ := by rw [← mul_add];exact Nat.mul_le_mul_left _ paid

theorem cached_last (hk : 16384 ≤ K) (hb : 8*K ≤ n.size)
    (hh : 2*H ≤ limbs n.size K)
    (hn : 1<n) (eq : n-1=T^2*v) (small : v<T) (bits : T < 2^(ls.sum+m+1))
    (extra : 3*m*K*(limbs n.size K)^2 ≤ s)
    (paid : cache K H (limbs n.size K) ls+s ≤ t) :
    15*n.size^2 ≤ 2*t := by
  have := last hn eq small bits
  have low := (Marked.MontGuard.layout hk hb).2.1
  let N := limbs n.size K
  calc
    _ ≤ 15*(K*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold N;omega) _)
    _ = 15*K*(K*N^2) := by ring
    _ ≤ 6*(ls.sum+m)*(K*N^2) := Nat.mul_le_mul_right _ (by omega)
    _ = 6*ls.sum*K*N^2+2*(3*m*K*N^2) := by ring
    _ ≤ 2*cache K H N ls+2*s := Nat.add_le_add (cash hh _ _) (Nat.mul_le_mul_left _ extra)
    _ ≤ _ := by rw [← mul_add];exact Nat.mul_le_mul_left _ paid

theorem cache_16384 (L : ℕ) :
    (LucasCache.total 16384 1 9 L ≤ 27*131072^2/50 ↔ L ≤ 1310) ∧
    (LucasCache.total 16384 1 9 L ≤ 53*131072^2/90 ↔ L ≤ 1429) ∧
    (166318246 + LucasCache.total 16384 1 9 L + 1 ≤ 11453802336 + 49153 ↔ L ≤ 1594) := by
  rw [LucasCache.total_eq]
  norm_num
  omega

end BitRace.ShortOrder.SquarePart.Cost

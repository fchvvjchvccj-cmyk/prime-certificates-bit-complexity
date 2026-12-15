import LucasTileRoom
import LucasTilePair

/-! 装好控制带后的分流时钟与整趟搬运的必要预算。
G 是一趟至多完成的原始数位轮数，不是整次平方的数量。 -/
namespace BitRace.EF.Criterion.LucasTileClock
open Sweep LucasSweep LucasPair
variable {K H N L G b T r : ℕ}

def pass (K N : ℕ) := (12*K+8)*N+4

theorem costEq (K N : ℕ) : cost (bits K) N = pass K N := by unfold pass cost bits;ring

theorem physical (K H N : ℕ) [NeZero H] :
    cost (LucasTiles.width K H) N = pass K (H*N) := by
  rw [← costEq]
  unfold cost
  rw [LucasTiles.width_eq]
  ring

def rounds (N L : ℕ) := if N%3=0 then L*(N/3) else if N=1 then L else trips (L*N)

theorem exactTime (K N L : ℕ) :
    LucasTileDispatch.total K N L = (rounds N L+1)*pass K N+L := by
  unfold LucasTileDispatch.total rounds LucasTileSingle.total LucasBridge.total
  rw [costEq,physical]
  split_ifs
  · rw [show 3*(N/3)=N by omega];ring
  all_goals ring

theorem enough (N L : ℕ) : L*N ≤ 3*rounds N L := by
  unfold rounds trips
  split_ifs
  · rw [mul_left_comm,show 3*(N/3)=N by omega]
  · subst N;omega
  · omega

theorem multiply (hb : b ≤ K*N) (work : L*N ≤ G*r) (pay : r*pass K N ≤ T) :
    12*L*b^2 ≤ G*K*T := by
  calc
    _ ≤ 12*L*(K*N)^2 := by gcongr
    _ = K*((L*N)*(12*K*N)) := by ring
    _ ≤ K*((G*r)*pass K N) := by
      have h : 12*K*N ≤ pass K N := by unfold pass;rw [add_mul];omega
      gcongr
    _ = G*K*(r*pass K N) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ pay

theorem cubic (hb : b ≤ K*N) (L : ℕ) :
    12*L*b^2 ≤ 3*K*LucasTileDispatch.total K N L := by
  apply multiply hb (enough N L)
  rw [exactTime,add_mul]
  omega

theorem double (hb : b ≤ K*(H*N)) [NeZero H] (L : ℕ) :
    12*L*b^2 ≤ (2*H)*K*LucasTilePair.total K H N L := by
  apply multiply (N := H*N) (r := trips (L*N)) hb
  · rw [show L*(H*N)=H*(L*N) by ring,show 2*H*trips (L*N)=H*(2*trips (L*N)) by ring]
    exact Nat.mul_le_mul_left _ (by unfold trips;omega)
  · rw [LucasTilePair.total,physical]
    exact Nat.le_add_right _ _

theorem necessary (hb : 0 < b) (lower : 12*L*b^2 ≤ G*K*T) (cap : T ≤ 16*b^2/25) :
    75*L ≤ 4*G*K := by
  have h := Nat.mul_le_mul_left (G*K) ((Nat.le_div_iff_mul_le (by decide : 0<25)).mp cap)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4*b^2)
  linarith only [lower,h]

theorem obstruction (hb : 0 < b) (fit : b ≤ K*N) (long : 4*K < 25*L) :
    16*b^2/25 < LucasTileDispatch.total K N L := by
  by_contra! cap
  have := necessary hb (cubic fit L) cap
  omega

theorem full (hb : 0 < b) (fit : b ≤ 16384*N) (hl : 2622 ≤ L) :
    16*b^2/25 < LucasTileDispatch.total 16384 N L :=
  obstruction hb fit (by omega)

theorem window (L : ℕ) :
    (L+LucasTileDispatch.total 16384 9 L ≤ 16*131072^2/25 ↔ L ≤ 2070) ∧
    (L+LucasBridge.total 16384 9 L ≤ 16*131072^2/25 ↔ L ≤ 1380) := by
  rw [exactTime,LucasBridge.total_eq]
  norm_num [rounds,pass]
  omega

theorem prices :
    pass 16384 9 = 1769548 ∧
    2070 + LucasTileDispatch.total 16384 9 2070 + 4449509 = 16*131072^2/25 ∧
    131072 + LucasTileDispatch.total 16384 9 131072 = 695816618060 ∧
    262144 + LucasTileDispatch.total 16384 18 262144 > 16*262144^2/25 := by decide +kernel

end BitRace.EF.Criterion.LucasTileClock

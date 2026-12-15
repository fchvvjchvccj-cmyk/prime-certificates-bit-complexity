import RaceFeedSeparate

/-! 比较同一列数下合并入口和两帧入口。分开写出预处理和末乘各自的费用。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)

open LucasSweep (bits)

theorem count (K j N : ℕ) :
    Zip.costFrom K j N=(4*j*N+2*N^2+3*N)*(bits K+1)+4*N+1 := by
  induction N generalizing j with
  | zero => simp [Zip.costFrom]
  | succ N ih =>
    rw [Zip.costFrom,ih]
    unfold Zip.turnCost LucasMove.price
    ring

theorem alignCost (K N : ℕ) :
    Zip.cost K N=(2*N^2+3*N)*(3*K+2)+4*N+3 := by
  rw [Zip.cost,count,bits];ring

theorem compactCost (K N : ℕ) (hn : 0<N) :
    ticks K N+K*N=(16*K+8)*N^2+4*N := by rw [saved K hn,Mont.bill_eq]

theorem splitCost (K N : ℕ) (hn : 0<N) :
    Zip.time K N=(22*K+12)*N^2+(8*K+14)*N+3 := by
  have h := compactCost K N hn
  rw [Zip.time,alignCost]
  apply Nat.add_right_cancel (m:=K*N)
  rw [add_assoc,h];ring

def separateMove (K N : ℕ) :=
  LucasMove.price (bits K) (bits K) N+
  LucasMove.price (bits K) (MulDigit.width K) N+Mont.bill K N

theorem avoided (K N : ℕ) (hn : 0<N) :
    separateMove K N=ticks K N+(14*K+8)*N+4 := by
  rw [separateMove,←saved K hn]
  unfold LucasMove.price bits MulDigit.width
  ring

theorem examples : ticks 32 3+2=4598 ∧ Zip.cost 32 3=2661 ∧ Zip.time 32 3+2=7259 ∧
    separateMove 32 3+2=5970 ∧ ticks 16384 9+2=21086894 ∧
    Zip.cost 16384 9=9290145 ∧ Zip.time 16384 9+2=30377039 ∧
    separateMove 16384 9+2=23151354 ∧ ticks 5 1+2=89 ∧ Zip.time 5 1+2=181 := by
  decide +kernel

end BitRace.OrbitEnd.Feed

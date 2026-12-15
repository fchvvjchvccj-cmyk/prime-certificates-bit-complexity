import LucasTileBand
import LucasTileLimit

/-! 一套地址编号供任意帧长和段长复用，统一计算前缀读入到进入后继的费用。
终检、停机和随机位费用由真实后继的运行树给出。 -/
namespace BitRace.EF.Criterion.LucasTileLoop
open BitRace.Replay Sweep LucasSweep LucasTileBand
variable {K N n t x v k : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

theorem numbering (hk : 5 ≤ K) (S : Type) [Fintype S] :
    ∃ k, ∃ j : BitRace.Replay.Addr (LucasTileBand.Place K S) ≃ Fin (k+1),
      j (active (atSlot 0)) = 0 ∧
      k+1 ≤ Fintype.card (LucasTileRoom.Bank K) + 3*Fintype.card S := by
  obtain ⟨k,j,h⟩ := BitRace.Replay.addresses (S := LucasTileBand.Place K S) (atSlot 0)
  refine ⟨k,j,h,?_⟩
  have eq := Fintype.card_congr j
  rw [Fintype.card_fin] at eq
  exact eq ▸ LucasTileBand.addresses hk S

theorem compiled (d : Codec K) (e : Codec (K*3)) (out : S)
    (next : S → Cmd (LucasTileBand.Place K S))
    (j : BitRace.Replay.Addr (LucasTileBand.Place K S) ≃ Fin (k+1)) (zero : j (active (atSlot 0)) = 0)
    (hN : 0 < N) (ho : Odd n) (hr : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z, z < 2*n → z ≡ (2^K)^N*v^(2^(t+1)) [MOD n] →
      Runs (program d e out next) (jump out) u (stack (ready d N z n) a) b tree)
    (c : Bits) (fuel : ℕ) :
    loop (compile j (program d e out next) false) false fuel 0 (tape t u) c
      (stack (ready d N x n) a) b [] =
      if tree.time c + LucasTileBand.total K N (t+1) + 1 ≤ fuel then
        some ((timed (LucasTileBand.total K N (t+1)) tree).accept c,[]) else none := by
  have h := (LucasTileBand.run d e out next hN ho hr hx hv r).ver j c fuel
  rw [zero,timed_time] at h
  exact h

theorem bounds {b L : ℕ} (hb : b ≤ K*N) (hn : 0 < N) (hl : 0 < L) :
    12*L*b^2 ≤ 3*K*LucasTileBand.total K N L ∧
    LucasTileBand.total K N L ≤ (24*K+27)*L*N^2 := by
  constructor
  · exact (LucasTileClock.cubic hb L).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · have h : LucasTileClock.rounds N L ≤ L*N := by
      unfold LucasTileClock.rounds LucasPair.trips
      split_ifs
      · exact Nat.mul_le_mul_left _ (by omega)
      · subst N;omega
      · omega
    have ht : 1 ≤ L*N := Nat.mul_pos hl hn
    have hs : L ≤ L*N := Nat.le_mul_of_pos_right _ hn
    have hp : LucasTileClock.pass K N ≤ (12*K+12)*N := by
      unfold LucasTileClock.pass
      rw [add_mul,add_mul];omega
    rw [LucasTileBand.total,LucasTileClock.exactTime]
    have h1 := Nat.mul_le_mul (show LucasTileClock.rounds N L+1 ≤ 2*(L*N) by omega) hp
    have h2 := hs.trans (Nat.le_mul_of_pos_right (L*N) hn)
    linarith only [h1,h2]

theorem sample :
    LucasTileBand.total 16384 9 2070 + 4447439 = 16*131072^2/25 ∧
    LucasTileBand.total 16384 9 2071 = 16*131072^2/25 + 861208 ∧
    LucasTileBand.total 16384 9 131072 = 695816749132 := by decide +kernel

end BitRace.EF.Criterion.LucasTileLoop

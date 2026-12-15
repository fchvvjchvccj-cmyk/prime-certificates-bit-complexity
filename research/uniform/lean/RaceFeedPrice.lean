import RaceFeedLive

/-! 三种入口均从各自已装好的内部帧开始。单列时独立流比合并入口多三步。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)
namespace Stream
open LucasSweep (bits Codec ready boot)

theorem costEq (K N : ℕ) :
    time K N=(12*K+8)*N^2+(3*K+6)*N+1 := by
  unfold time unit bits cost;ring

theorem extra (K N : ℕ) :
    time K N=LucasSweep.bill K N+(3*K+2)*N+1 := by
  rw [costEq,LucasSweep.bill_eq];ring

theorem zipGap (K N : ℕ) (hn : 0<N) :
    Zip.time K N=time K N+((10*K+4)*N^2+(5*K+8)*N+2) := by
  rw [splitCost K N hn,costEq];ring

theorem packedGap (K N : ℕ) (hn : 0<N) :
    ticks K N+(2*N+1)=time K N+4*K*N*(N-1) := by
  have h := compactCost K N hn
  rw [costEq,Nat.mul_sub, mul_one]
  have hl := Nat.mul_le_mul_left (4*K*N) hn
  have eq := Nat.sub_add_cancel (show 4*K*N≤4*K*N*N by simpa using hl)
  nlinarith

theorem one (K : ℕ) : time K 1=ticks K 1+3 := by
  have h := packedGap K 1 (by decide)
  simpa using h.symm

theorem cheaper {K N : ℕ} (hk : 0<K) (hn : 2≤N) : time K N<ticks K N := by
  have h := packedGap K N (by omega)
  have h₁ := Nat.mul_le_mul_right N (show 4≤4*K by omega)
  have h₂ := Nat.mul_le_mul_left (4*K*N) (show 1≤N-1 by omega)
  omega

theorem bound {K N : ℕ} (hk : 17≤K) (hn : 0<N) : time K N+2 ≤ 16*K*N^2 := by
  rw [costEq]
  have e : N≤N^2 := Nat.le_self_pow (by decide) N
  have h := Nat.mul_le_mul_left (3*K+6) e
  have r := Nat.mul_le_mul_right (N^2) hk
  by_cases a : N=1
  · subst N
    norm_num
    omega
  have hh : 4≤N^2 := Nat.pow_le_pow_left (show 2≤N by omega) 2
  nlinarith only [h,r,hh]

theorem window {K b : ℕ} (hk : 16384≤K) (hb : 8*K≤b) :
    let N := (b+K+1)/K
    512*(time K N+2)≤b^2 := by
  let N := (b+K+1)/K
  have hn : 0<N := (Nat.le_div_iff_mul_le (by omega : 0<K)).mpr (by omega)
  have h₀ : N*K≤b+K+1 := Nat.div_mul_le_self _ _
  have hs := Nat.pow_le_pow_left (show 4*(N*K)≤5*b by omega) 2
  have cap := Nat.mul_le_mul_right (b^2) hk
  have h := Nat.mul_le_mul_left (512*K) (bound (by omega : 17≤K) hn)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<K)
  change K*(512*(time K N+2))≤K*b^2
  nlinarith only [hs,h,cap,sq_nonneg b]

theorem numbers : time 32 3+2=3837 ∧ time 16384 9+2=16368321 ∧
    Zip.time 16384 9=time 16384 9+14008718 ∧ ticks 16384 9=time 16384 9+4718573 ∧
    time 32 1+2=497 ∧ time 5 1+2=92 := by decide +kernel

end Stream
end BitRace.OrbitEnd.Feed

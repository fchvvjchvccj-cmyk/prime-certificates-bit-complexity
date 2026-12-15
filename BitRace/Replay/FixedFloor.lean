import BitRace.RequestBarrier

/-! All leaves at an odd input pay the same scanner, dispatch, packing,
and guard costs, including those which fail before the continuation. -/
namespace BitRace.Dispatch

open Marked.MontGuard Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont
variable {K b M n : ℕ}

def fixed (K b : ℕ) :=
  let N := limbs b K
  BitRace.Frame.prefixFee b + (6*b+3) + (5*b+8 + N*(wide K+1)) +
    BitRace.Frame.feedCost K N (WordScan.width b+4) + BitRace.Frame.turnCost K N + total K N

theorem stored_length (z : Bits) : (Marked.base z).size = z.length+4 := by
  rw [← Nat.size_eq_bits_len, ← List.length_reverse, Marked.bits]
  simp

theorem fixed_lower (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    215*b^2 + 2*K*(28*b) ≤ 2*K*fixed K b := by
  let N := limbs b K
  let j := WordScan.width b + 4
  let S := j/K+1
  have kp : 0 < K := by omega
  have high : b ≤ K*N := (Nat.le_add_right b 2).trans (Marked.MontGuard.layout hk hb).2.1
  have cap : 3*b ≤ 8*(K*S) := by
    have h : j < (j/K+1)*K := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
    rw [mul_comm] at h
    unfold S
    have w : 3*b ≤ 8*j := by unfold j WordScan.width;omega
    omega
  have base : 100*K*N^2 ≤ total K N := by
    rw [total_eq]
    nlinarith only [Nat.zero_le (K*N),Nat.zero_le (N^2),Nat.zero_le N]
  have bill : 20*(K*N) ≤ Sweep.cost (wide K) N := by
    unfold Sweep.cost wide
    nlinarith
  have shift : 15*b^2 ≤ 2*K*BitRace.Frame.feedCost K N j := by
    have a := Nat.mul_le_mul high cap
    have h := Nat.mul_le_mul_left (K*S) bill
    change 15*b^2 ≤ 2*K*(j+1 + S*Sweep.cost (wide K) N)
    nlinarith only [a,h,Nat.zero_le (K*j),kp]
  have guard : 200*b^2 ≤ 2*K*total K N := by
    have le := Nat.pow_le_pow_left high 2
    nlinarith only [le,Nat.mul_le_mul_left K base]
  have rest : 28*b ≤ BitRace.Frame.prefixFee b + (6*b+3) +
      (5*b+8+N*(wide K+1)) + BitRace.Frame.turnCost K N := by
    unfold BitRace.Frame.prefixFee BitRace.Frame.turnCost wide
    nlinarith only [high,Nat.zero_le N,Nat.zero_le (WordScan.width b)]
  change 215*b^2 + 2*K*(28*b) ≤ 2*K*(BitRace.Frame.prefixFee b + (6*b+3) +
    (5*b+8+N*(wide K+1)) + BitRace.Frame.feedCost K N j + BitRace.Frame.turnCost K N + total K N)
  nlinarith only [guard,shift,Nat.mul_le_mul_left (2*K) rest]

namespace Job
variable {S : Type} {e : Lane K ≃ Sweep.Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S)

theorem exact_cost (hk : 16384 ≤ K) (hm : 8*K ≤ M) (big : M ≤ n.size)
    (ho : Odd n) {z : Bits} (len : z.length = WordScan.width n.size) :
    ((J.core hk hm).tree n).cost z = fixed K n.size + J.charged n z := by
  rw [((J.core hk hm).clocks n z len).2]
  change 2*n.size + 3*WordScan.width n.size + J.work n z + 6 = _
  rw [work,ite_eq_right (not_lt.mpr big),ite_eq_left ho]
  simp only [fixed,preCost,BitRace.Frame.cost,BitRace.Frame.packCost,
    stored_length,len,BitRace.Frame.prefixFee]
  omega

end Job
end BitRace.Dispatch

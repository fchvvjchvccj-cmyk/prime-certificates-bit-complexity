import BitRace.Replay.FixedFloor
import BitRace.CompletePrefix

/-! Exact remaining budget. The fixed prefix depends on the bit length
alone. Retry overhead depends on rejected mass, not on the number of
words represented by a computation. -/
namespace BitRace.Dispatch.Job

open Replay Finset ShortOrder.Prefix.Reuse EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep

variable {K M n p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S)

/-- Exact per-word budget for the odd continuation, including the known
difference between the generator clock and the verifier clock. -/
def Remaining (n c : ℕ) := ∀ z, reached K M n z →
  fixed K n.size + J.steps n z + 1 ≤ CM.V n.size + c + WordScan.width n.size

theorem verifier_clock (hk : 16384 ≤ K) (hm : 8*K ≤ M) (big : M ≤ n.size)
    (ho : Odd n) {z : Bits} (len : z.length = WordScan.width n.size) :
    ((J.core hk hm).tree n).time z + 1 + WordScan.width n.size =
      fixed K n.size + J.charged n z + 1 := by
  have cost := J.exact_cost hk hm big ho len
  rw [Tree.cost,len] at cost
  omega

theorem exact_deadline (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (big : M ≤ n.size) (c : ℕ) :
    (J.core hk hm).Deadline n c ↔ J.Remaining n c := by
  constructor
  · intro h z hit
    have len := hit.2.2.1
    have clock := J.verifier_clock hk hm big hit.2.1 len
    rw [charged,ite_eq_right (by simp [hit.2.2.2]),((J.core hk hm).clocks n z len).1] at clock
    have := h z len
    omega
  · intro h z len
    by_cases hit : reached K M n z
    · have clock := J.verifier_clock hk hm big hit.2.1 len
      rw [charged,ite_eq_right (by simp [hit.2.2.2]),((J.core hk hm).clocks n z len).1] at clock
      have := h z hit
      omega
    have base : 2048 ≤ n.size := by omega
    have vs := CM.two_sq_lt_three_V base
    change 2*n.size + 2*WordScan.width n.size + J.work n z + 7 ≤ CM.V n.size + c
    rw [work,ite_eq_right (not_lt.mpr big)]
    by_cases ho : Odd n
    · rw [ite_eq_left ho]
      have g : Frame.reject K n (Marked.base z) = true := by
        by_contra! no
        exact hit ⟨big,ho,len,Bool.eq_false_iff.mpr no⟩
      rw [charged,ite_eq_left g]
      have lo := Nat.size_le_size (Frame.raw_base base len).2.le
      have share := Frame.share (Q := 64) hk (by omega) (hm.trans big) lo
      have := WordScan.width_pos n.size
      unfold Frame.full Frame.prefixFee at share
      unfold preCost
      omega
    rw [ite_eq_right ho]
    have w := WordScan.width_small (b := n.size) (by omega)
    have p : 2048*n.size ≤ n.size^2 := by nlinarith
    omega

theorem exact_retry (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size) :
    let t := (J.core hk hm).tree p
    t.Pays p.size ↔
      (fixed K p.size : ℚ) + (∑ z ∈ t.leaves, weight z * J.charged p z)
        + (CM.U p.size : ℚ) * (t.bad.sum weight) < CM.U p.size := by
  let t := (J.core hk hm).tree p
  have ho := no_even_prime hp (by omega)
  have eq : ∑ z ∈ t.leaves, weight z * (t.cost z : ℚ) =
      (fixed K p.size : ℚ) + ∑ z ∈ t.leaves, weight z * J.charged p z := by
    calc
      _ = ∑ z ∈ t.leaves, (weight z * (fixed K p.size : ℚ) + weight z * J.charged p z) := by
        apply sum_congr rfl
        intro z hz
        have len := ((J.core hk hm).leaf p z).mp hz
        unfold t
        rw [J.exact_cost hk hm big ho len,Nat.cast_add,mul_add]
      _ = _ := by rw [sum_add_distrib,← sum_mul,t.mass_one, one_mul]
  change t.Pays p.size ↔ (fixed K p.size : ℚ) + (∑ z ∈ t.leaves, weight z * J.charged p z)
    + (CM.U p.size : ℚ) * (t.bad.sum weight) < CM.U p.size
  rw [Tree.Pays,eq,Tree.bad_mass]
  constructor <;> intro h <;> linarith only [h]

end BitRace.Dispatch.Job

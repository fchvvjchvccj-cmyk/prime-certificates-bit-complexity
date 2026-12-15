import BitRace.Replay.PriceThreshold

/-! Limits on the sum of all actual transfers. No assumption that each
residue has a fixed representation is necessary for these implications. -/
namespace BitRace.Dispatch.Job

open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open ShortOrder.Prefix.Reuse

variable {K M n : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S)

theorem fixed_linear (hk : 16384 ≤ K) (hb : 8*K ≤ n) : 28*n ≤ fixed K n := by
  have h := fixed_lower hk hb
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*K)
  omega

/-- A verifier bound on rejecting extensions of complete leaves also
bounds every reached continuation, including accepted prefixes. -/
theorem verifier_cut {c : ℕ} {z : Bits} (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hit : reached K M n z) (hc : c ≤ n.size) (clock : (J.core hk hm).Deadline n c) :
    3*J.steps n z < 2*n.size*(n.size-2) := by
  obtain ⟨big,odd,len,pass⟩ := hit
  have low := fixed_linear hk (hm.trans big)
  have times := J.exact_cost hk hm big odd len
  rw [((J.core hk hm).clocks n z len).2,charged,ite_eq_right (by simp [pass])] at times
  have bound := clock z len
  have short := WordScan.width_small (b := n.size) (by omega)
  have cap := CM.V_le_U n.size
  have u := CM.U_upper n.size
  have hb : 65 ≤ n.size := by omega
  rw [Nat.mul_sub]
  have lo : 2*n.size*2 ≤ 2*n.size*n.size := Nat.mul_le_mul_left _ (by omega)
  have hi : 2*n.size*n.size = 2*n.size^2 := by ring
  omega

theorem width_cut {m t : ℕ} (small : 3*t < 2*n.size*(n.size-2)) {r : ShortOrder.Prefix.Report}
    (big : Large n r) (built : Depth r m) : 3*t < 4*m*n.size := by
  have len := big.depth built
  apply small.trans_le
  have h := Nat.mul_le_mul_left (2*n.size) (by omega : n.size-2 ≤ 2*m)
  exact h.trans_eq (by ring)

/-- For a winning generator, this share of *all* words cannot even
afford 4b/3 measured transfers per charged level, averaged over levels. -/
theorem compressed_words (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : n.Prime) (big : M ≤ n.size)
    (good : J.Covers) (gen : ((J.core hk hm).tree n).Pays n.size) :
    ∃ D : Finset Bits, 3/2*tax K*(n.size:ℚ)+55/2 < n.size*D.sum weight ∧
      ∀ z ∈ D, reached K M n z ∧ high K n z ∧ J.yes n z = true ∧
        ∀ r : ShortOrder.Prefix.Report, Large n r → ∀ m, Depth r m →
          3*J.steps n z < 4*m*n.size := by
  obtain ⟨D,sz,ok⟩ := J.compressed_escape hk hm hp big good gen
  refine ⟨D,sz,?_⟩
  intro z mem
  obtain ⟨hit,hi,yes,cost⟩ := ok z mem
  exact ⟨hit,hi,yes,fun _ r _ d => width_cut cost r d⟩

end BitRace.Dispatch.Job

import BitRace.Replay.Frequency
import BitRace.Replay.RateFloor

/-! Pay for at most r failed attempts per successful one on average.
The continuation may use a criterion unrelated to multiplicative order. -/
namespace BitRace.Dispatch.Job

open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M r p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} (J : Job e d M S)

/-- Uniform prefix allowance for fixed length and a fixed block width. -/
theorem fixed_share {q b : ℕ} (hk : 16384 ≤ K) (fits : 236*q ≤ K)
    (hb : 8*K ≤ b) : q * fixed K b ≤ b^2 := by
  let n := 2^(b-1)
  have sz : n.size = b := by
    have pos : 0 < b := by omega
    unfold n
    rw [Nat.size_pow]
    omega
  let z := List.replicate (WordScan.width b) false
  have len : z.length = WordScan.width n.size := by simp [z,sz]
  have hs : 2048 ≤ n.size := by omega
  have hx := Nat.size_le_size (Frame.raw_base hs len).2.le
  have h := Frame.share hk fits (hb.trans_eq sz.symm) hx
  have eq : fixed K b = Frame.full K n (Marked.base z)+(6*n.size+3) := by
    simp only [fixed,Frame.full,Frame.cost,Frame.packCost,stored_length,len,sz]
    omega
  rw [eq,← sz]
  exact h

/-- Rates need only be proved on primes. The composite budget can be
larger than the budget for a failed prime trial. -/
theorem assemble_frequency [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (safe : J.Safe) (freq : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Frequent hk hm r p)
    (leaf : ∀ p : ℕ, p.Prime → M ≤ p.size → ∃ s f,
      J.Limits p s f ∧ fixed K p.size + s + r*(fixed K p.size+f) < CM.U p.size)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p 0)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n 0) : D3.Frozen := by
  refine J.assemble (a := 0) (c := 0) hk hm safe ?_
    (fun p hp hb => (J.exact_deadline hk hm hb 0).mpr (e2 p hp hb))
    (fun n hn hb => (J.exact_deadline hk hm hb 0).mpr (e3 n hn hb))
  intro b hb p hp hs
  subst b
  obtain ⟨s,f,h,cost⟩ := leaf p hp hb
  exact J.by_frequency hk hm hp hb (freq p hp hb) h cost

theorem prime_limit {f : ℕ} (hk : 16384 ≤ K) (hm : 8*K ≤ M) (big : M ≤ p.size)
    (short : f ≤ p.size^2/2) (h : J.Limits p (p.size^2/2) f) : J.Remaining p 0 := by
  have pre := fixed_share hk (by omega : 236*69 ≤ K) (hm.trans big)
  have vs := CM.two_sq_lt_three_V (by omega : 2048 ≤ p.size)
  intro z hz
  obtain ⟨yes,no⟩ := h z hz
  cases eq : J.yes p z with
  | true => have := yes eq; omega
  | false => have := no eq; omega

/-- Ten per cent of the whole sampler is enough under the indicated
asymmetric budgets. The figure includes all guard failures. -/
theorem tenth [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (safe : J.Safe)
    (freq : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Frequent hk hm 9 p)
    (limits : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Limits p (p.size^2/2) (p.size^2/512))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n 0) : D3.Frozen := by
  refine J.assemble_frequency hk hm safe freq ?_
    (fun p hp hb => J.prime_limit hk hm hb (by omega) (limits p hp hb)) e3
  intro p hp big
  refine ⟨_,_,limits p hp big,?_⟩
  have pre := fixed_share hk (by omega : 236*69 ≤ K) (hm.trans big)
  have vs := CM.two_sq_lt_three_V (by omega : 2048 ≤ p.size)
  have uv := CM.V_le_U p.size
  omega

theorem any_constant [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hr : 1 ≤ r) (fits : 2832*(r+1) ≤ K) (safe : J.Safe)
    (freq : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Frequent hk hm r p)
    (limits : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Limits p (p.size^2/2) (p.size^2/(12*r)))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n 0) : D3.Frozen := by
  have small (p : ℕ) : p.size^2/(12*r) ≤ p.size^2/2 := by
    have h := Nat.mul_div_le (p.size^2) (12*r)
    have lo := Nat.mul_le_mul_right (p.size^2/(12*r)) (by omega : 2 ≤ 12*r)
    omega
  refine J.assemble_frequency hk hm safe freq ?_
    (fun p hp hb => J.prime_limit hk hm hb (small _) (limits p hp hb)) e3
  intro p hp big
  refine ⟨_,_,limits p hp big,?_⟩
  have pre := fixed_share hk (by omega : 236*(12*(r+1)) ≤ K) (hm.trans big)
  have vs := CM.two_sq_lt_three_V (by omega : 2048 ≤ p.size)
  have uv := CM.V_le_U p.size
  have h := Nat.mul_div_le (p.size^2) (12*r)
  have half : 2*(p.size^2/2) ≤ p.size^2 := by omega
  nlinarith only [pre,h,half,vs,uv]

end BitRace.Dispatch.Job

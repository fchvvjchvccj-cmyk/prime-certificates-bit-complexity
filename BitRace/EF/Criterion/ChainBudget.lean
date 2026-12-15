import BitRace.EF.Criterion.Chain
import BitRace.EF.Criterion.Balanced
import BitRace.EF.Criterion.ProductBudget

/-! 将可执行分治次数接到固定控制器的实际费用，明确保留逐次执行的前提。 -/

namespace BitRace.EF.Criterion.Mont

open BitRace.Replay Binary

variable {n K N c t u q x : ℕ} {T : Shared.Block}

theorem size_le (hn : 0 < n) (hR : 4*n ≤ (2^K)^N) : n.size ≤ K*N := by
  rw [Nat.size_le,pow_mul]
  omega

theorem action_lower (hn : 0 < n) (hR : 4*n ≤ (2^K)^N) :
    20*n.size^2 ≤ K*action K N := by
  have hs := Nat.pow_le_pow_left (size_le hn hR) 2
  rw [mul_pow] at hs
  rw [action_eq]
  nlinarith only [hs,Nat.zero_le (K*N^2),Nat.zero_le (K^2*N),
    Nat.zero_le (K*N),Nat.zero_le K]

theorem over_limit (hk : 0 < K) (hn : 0 < n) (hR : 4*n ≤ (2^K)^N)
    (hb : 65 ≤ n.size) (hc : K ≤ 20*c) (ht : c * action K N ≤ t) :
    CM.V n.size < CM.U n.size ∧ CM.U n.size < t := by
  have h₁ : n.size ^ 2 ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ ≤ 20 * c * n.size^2 := Nat.mul_le_mul_right _ hc
      _ = c * (20 * n.size^2) := by ring
      _ ≤ c * (K * action K N) := Nat.mul_le_mul_left _ (action_lower hn hR)
      _ = K * (c * action K N) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have h₂ : n.size * (n.size-1) ≤ n.size ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact ⟨CM.V_lt_U hb, (CM.U_lt_mul_pred hb).trans_le (h₂.trans h₁)⟩

theorem big (hb : 65 ≤ n.size) : 2 < n := by
  by_contra! h
  have : n.size ≤ 2 := Nat.size_le.mpr (by omega)
  omega

theorem linked_count (hn : 2 < n) (hu : n = q*u+1) : n.size ≤ calls u + calls q + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ,pow_add,hu]
  have hh := Nat.mul_le_mul (Shared.calls_cover u) (Shared.calls_cover q)
  rw [mul_comm u] at hh
  omega

theorem two_chains (hk : 0 < K) (hn : 0 < n) (hR : 4*n ≤ (2^K)^N)
    (hb : 65 ≤ n.size) (hK : K+20 ≤ 20*n.size) (hu : n = q*u+1) :
    CM.V n.size < CM.U n.size ∧
    CM.U n.size < clock K N (calls u) + clock K N (calls q) := by
  apply over_limit (c := calls u + calls q) hk hn hR hb
  · have := linked_count (big hb) hu
    omega
  · rw [add_mul,clock,clock]
    omega

theorem first_chain (hk : 0 < K) (hn : 0 < n) (hR : 4*n ≤ (2^K)^N)
    (hb : 65 ≤ n.size) (hK : K+20 ≤ 20*n.size) (tree : Tree) (z : Bits) :
    CM.U n.size < (Sweep.timed (clock K N (calls (n-1))) tree).time z := by
  rw [Sweep.timed_time,clock]
  apply (over_limit (c := calls (n-1)) hk hn hR hb _ _).2
  · have h := linked_count (q := 1) (u := n-1) (n := n) (big hb) (by omega)
    have : calls 1 = 0 := by rw [calls,compute]; simp
    omega
  · omega

theorem shared_over (hk : 0 < K) (hn : 0 < n) (hR : 4*n ≤ (2^K)^N)
    (hb : 65 ≤ n.size) (hK : 3*K ≤ 20*n.size) (hT : Shared.valid T)
    (hs : Shared.check n x T = true) (ht : (Shared.solve n x false T).powers*action K N ≤ t) :
    CM.V n.size < CM.U n.size ∧ CM.U n.size < t :=
  over_limit hk hn hR hb (by have := Shared.success_cost hT hs; omega) ht

end BitRace.EF.Criterion.Mont

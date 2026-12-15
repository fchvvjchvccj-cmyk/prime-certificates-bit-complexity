import BitRace.Replay.Composite.Sparse
import BitRace.Replay.Composite.Adversarial
import BitRace.Replay.Composite.Power
import BitRace.Replay.Composite.Digits
import BitRace.Replay.Composite.Columns
import BitRace.Replay.Composite.LastGcd

namespace BitRace.Replay.Composite

/-- 单独的 E3 长度等价不需要素数覆盖或 E2。 -/
theorem unrestricted {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1)) :
    Nonprimes (P.machine e) ↔ AllNonprimes (P.machine e) := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨max u 65,fun b hb n hn hs c => ?_⟩
    have ht := ((P.tree n).rejection_complete (b := b) (by omega)).mp
      (fun z hz _ => h b (by omega) n hn hs z hz)
    obtain ⟨z,hz,hc⟩ := (P.tree n).dominated c
    exact lt_of_le_of_lt (Nat.succ_le_succ hc) (ht z hz)
  · rintro ⟨u,h⟩
    exact ⟨u,fun b hb n hn hs c _ => h b hb n hn hs c⟩

open Screen

variable {Q S : Type} {k : ℕ} {W : Screen.Filter Q} (B : Backend W S)
    (e : Addr (State Q S ⊕ OddPlan.Extra) ≃ Fin (k+1))

/-- 在同一个编译结果上得到必要且充分的后端义务。 -/
theorem exact_e3 : Nonprimes ((plan B).plan.machine e) ↔
    ∃ b₀ ≥ 65, ∀ n : ℕ, n % 2 = 1 → b₀ ≤ n.size → ¬ n.Prime → ¬ W.blocks n →
      ∀ z ∈ (B.tree n).leaves, 2*n.size + (B.tree n).ticks z + z.length + 2 < CM.V n.size := by
  rw [unrestricted]
  constructor
  · rintro ⟨u,h⟩
    refine ⟨max 65 u, by omega, fun n ho hb hn hw z hz => ?_⟩
    have ht := h n.size (by omega) n hn rfl z
    rw [clock B e ho,ite_eq_right hw,Tree.time_ticks hz] at ht
    omega
  · rintro ⟨u,hu,h⟩
    exact all_nonprimes B e hu h

/-- 每次判别式分配十二分之一的平方预算，其余费用必须包含入口和收尾。
    参数与费用分解是调用者必须证明的路径事实。 -/
theorem sufficient {b₀ : ℕ} (hb : 2048 ≤ b₀)
    (h : ∀ n : ℕ, n % 2 = 1 → b₀ ≤ n.size → ¬ n.Prime → ¬ W.blocks n →
      ∀ z ∈ (B.tree n).leaves, ∃ K N r t : ℕ, 100000 ≤ K ∧ 1 ≤ N ∧ K*N ≤ 3*n.size ∧
        2*n.size + (B.tree n).ticks z + z.length + 2 ≤ t + r * Digits.allowance K N ∧
        12*t + r*n.size^2 ≤ 8*n.size^2) :
    AllNonprimes ((plan B).plan.machine e) := by
  apply all_nonprimes B e (b₀ := b₀) (by omega)
  intro n ho hl hn hw z hz
  obtain ⟨K,N,r,t,hk,hN,hb',hcost,ht⟩ := h n ho hl hn hw z hz
  have ha := Nat.mul_le_mul_left r (Digits.small_share hk hN hb')
  have hv := CM.two_sq_lt_three_V (hb.trans hl)
  nlinarith only [ha,hv,hcost,ht]

end BitRace.Replay.Composite

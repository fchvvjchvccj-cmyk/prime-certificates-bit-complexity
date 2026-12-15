import LucasTileRoom

/-! 比较直接实例化的状态类型。此处不排除只编码可达状态、删减工作轨或改变调度。 -/
namespace BitRace.EF.Criterion.LucasTileLimit
open Sweep LucasSweep LucasPair
open LucasTileRoom (Bank)
variable {K H : ℕ}

theorem upper (hk : 16 ≤ K) : Fintype.card (Bank K) < 2^(27*K) := by
  rw [Fintype.card_prod,LucasStates.pc (A := LucasFive.Old K),
    show Fintype.card LucasBridge.Mode = 3 by decide]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (LucasCeiling.upper (by omega : 5 ≤ K)) (LucasCeiling.pcUpper K)))
  have hb : 65536 ≤ 2^K := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  calc
    _ < 65536^2*(2^K)^25 := by
      have z : 0 < (2^K)^25 := by positivity
      linarith only [z]
    _ ≤ (2^K)^2*(2^K)^25 := by gcongr
    _ = 2^(27*K) := by rw [← pow_add,mul_comm 27 K,pow_mul]

private theorem storage (w : ℕ) : 2^w ≤ Fintype.card (PC Unit w) := by
  let f : Column w → PC Unit w := fun c => .rd false () ⟨c.val,c.property.le⟩
  have hf : Function.Injective f := by
    intro x y he
    simp only [f,PC.rd.injEq,true_and] at he
    exact Subtype.ext (congrArg (fun b : Buffer w => b.val) he)
  have h := Fintype.card_le_of_injective f hf
  have he : Fintype.card (Column w) = Fintype.card (Fin w → Bool) := Fintype.card_congr (Equiv.vectorEquivFin Bool w)
  rw [he,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin] at h
  exact h

private theorem physical (hh : 1 ≤ H) :
    2^(3*(K*H)) ≤ Fintype.card (PC Unit (LucasTiles.width K H)) := by
  apply le_trans _ (storage _)
  apply Nat.pow_le_pow_right (by decide)
  unfold LucasTiles.width bits
  rw [add_mul,add_mul,mul_assoc]
  omega

private theorem core (K : ℕ) : 2^(4*K) ≤ Fintype.card (Core K) := by
  rw [LucasPacking.cores,mul_comm 4 K,pow_mul]
  exact Nat.le_mul_of_pos_left _ (by decide)

/-- 单轮原样保留全状态时，四列窗口已超出旧地址。 -/
theorem single (hk : 16 ≤ K) (hh : 4 ≤ H) :
    Fintype.card (Bank K) < Fintype.card (LucasTileSingle.Node K H) := by
  rw [LucasStates.pc (A := Mont.State (K*H))]
  apply lt_of_lt_of_le (upper hk)
  apply le_trans _ (Nat.mul_le_mul (core _) (physical (by omega)))
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_left K hh
  omega

/-- 双轮即使忽略前瞻和模式开销，两列窗口的直接实现也超额。 -/
theorem paired (hk : 16 ≤ K) (hh : 2 ≤ H) :
    Fintype.card (Bank K) < Fintype.card (LucasTilePair.Node K H) := by
  conv_rhs => rw [LucasStates.pc (A := LucasPair.State (K*H) × Look (K*H)),Fintype.card_prod]
  have hl : 0 < Fintype.card (Look (K*H)) := Fintype.card_pos_iff.mpr ⟨(none,none)⟩
  have hp := (LucasPacking.stages (K*H)).trans (Nat.le_mul_of_pos_right _ hl)
  have hc : 2^(3*(K*H)) ≤ Fintype.card (Col (K*H)) := by
    rw [LucasPacking.columns,bits]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs := (Nat.mul_le_mul (Nat.mul_le_mul (core _) hc) (core _)).trans hp
  apply lt_of_lt_of_le (upper hk)
  apply le_trans _ (Nat.mul_le_mul hs (physical (by omega)))
  rw [← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_left K hh
  omega

end BitRace.EF.Criterion.LucasTileLimit

import LucasTileDispatch
import LucasTilePair
import LucasCeiling

/-! 整个分流器的控制地址，包括计数、门控和两个后端。下界只比较当前类型。 -/
namespace BitRace.EF.Criterion.LucasTileRoom
open Sweep LucasSweep LucasPair
open LucasTiles (width)
open LucasBridge (Mode)
open LucasFive (Old)
variable {K H : ℕ}

abbrev Bank (K : ℕ) := Mode × PC (Old K) (bits K)

private theorem lower (hk : 5 ≤ K) : 131072*(2^K)^25 ≤ Fintype.card (Bank K) := by
  rw [Fintype.card_prod,LucasStates.pc (A := Old K)]
  have hm : 0 < Fintype.card Mode := Fintype.card_pos_iff.mpr ⟨.pair⟩
  apply le_trans _ (Nat.le_mul_of_pos_left _ hm)
  rw [show (25:ℕ) = 22+3 by decide,pow_add,← mul_assoc]
  exact Nat.mul_le_mul (LucasRoom.floor hk) (LucasRoom.pcLower K)

private theorem narrow (hk : 5 ≤ K) :
    16*Fintype.card (Mode × LucasBridge.Node K) ≤ Fintype.card (Bank K) := by
  have hc : 1 ≤ Fintype.card (Col K) := by rw [LucasPacking.columns];exact Nat.one_le_pow _ _ (by decide)
  have hs : 16 ≤ Fintype.card (LucasThin.Thin K) := by
    rw [LucasStates.thin_size]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 2*K+1)
  have hw : 1 ≤ Fintype.card (LucasWatch.Small K) := by
    exact (Nat.one_le_pow _ _ (by decide)).trans (LucasStop.watch_bits K hk).1.le
  have h : 16*Fintype.card (LucasPair.State K × Look K) ≤ Fintype.card (Old K) := by
    change _ ≤ Fintype.card ((Col K × LucasThin.Stored K) × LucasWatch.Small K)
    conv_rhs => rw [Fintype.card_prod]
    apply le_trans _ (Nat.le_mul_of_pos_right _ hw)
    conv_rhs => rw [Fintype.card_prod]
    apply le_trans _ (Nat.le_mul_of_pos_left _ hc)
    simp only [LucasThin.Stored,Fintype.card_sum,Fintype.card_prod] at hs ⊢
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hs).trans (Nat.le_add_right _ _))
  rw [Fintype.card_prod,Fintype.card_prod,LucasStates.pc (A := LucasPair.State K × Look K),
    LucasStates.pc (A := Old K),mul_left_comm,← mul_assoc 16]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

private theorem three (K : ℕ) :
    Fintype.card (LucasTileSingle.Node K 3) ≤ 3072*(2^K)^21 := by
  rw [LucasStates.pc (A := Mont.State (K*3)),LucasPacking.cores]
  apply le_trans (Nat.mul_le_mul_left _ (LucasCeiling.buffer _))
  rw [show LucasTiles.width K 3 = K*9+5 by unfold LucasTiles.width bits;omega,pow_add,pow_mul,pow_mul]
  exact le_of_eq (by ring)

theorem room (hk : 5 ≤ K) (S : Type) [Fintype S] :
    3*Fintype.card (LucasTileDispatch.Place K S) + 32 ≤ Fintype.card (Bank K) + 3*Fintype.card S := by
  have h := narrow hk
  rw [Fintype.card_prod] at h
  have m (i : ℕ) (hi : i ≤ 25) : (2^K)^i ≤ (2^K)^25 := Nat.pow_le_pow_right (by positivity) hi
  have p : 1 ≤ (2^K)^25 := Nat.one_le_pow _ _ (by positivity)
  simp only [LucasTileDispatch.Place,LucasBridge.Addr,Fintype.card_sum,Fintype.card_option,
    Fintype.card_prod (α := Mode) (β := LucasBridge.Node K),LucasPacking.cores,
    LucasStates.pc (A := Fin 3),Fintype.card_fin]
  linarith only [h,lower hk,three K,LucasCeiling.pcUpper K,p,m 3 (by decide),
    m 4 (by decide),m 21 (by decide)]

theorem addresses (hk : 5 ≤ K) (S : Type) [Fintype S] :
    Fintype.card (LucasTileDispatch.Place K S) ≤ Fintype.card (Bank K ⊕ S) := by
  rw [Fintype.card_sum (α := Bank K)]
  have := room hk S
  omega

end BitRace.EF.Criterion.LucasTileRoom

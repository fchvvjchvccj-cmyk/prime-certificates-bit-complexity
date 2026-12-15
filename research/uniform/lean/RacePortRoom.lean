import RacePortSize

/-! 两份独立输入与同源程序均计入末乘以及编译后所有地址。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}

abbrev Old (K : ℕ) := LucasBridge.Mode × Sweep.PC (LucasFive.Old K) (LucasSweep.bits K)

set_option synthInstance.maxSize 4096 in
theorem room (hk : 5≤K) (hn : N≤12) :
    Fintype.card (Replay.Addr (Entry.Ctrl K N)) ≤ Fintype.card (Old K) ∧
    Fintype.card (Replay.Addr (Double K N)) ≤ Fintype.card (Old K) := by
  let B := (2^K)^22*P K
  have h : 131072*B ≤ Fintype.card (Old K) := by
    unfold Old
    rw [Fintype.card_prod,LucasStates.pc (A:=LucasFive.Old K)]
    have m : 0<Fintype.card LucasBridge.Mode := Fintype.card_pos_iff.mpr ⟨.pair⟩
    apply le_trans _ (Nat.le_mul_of_pos_left _ m)
    unfold B
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (LucasRoom.floor hk)
  have pos : 1≤B := by
    apply le_trans _ (Nat.mul_le_mul_left _ (LucasRoom.pcLower K))
    rw [←pow_add]
    exact Nat.one_le_pow _ _ (by positivity)
  have buf : Fintype.card (Buffer (K*N))+1 ≤ 2*B := by
    apply le_trans (LucasStates.buf _)
    rw [pow_succ',pow_mul]
    apply Nat.mul_le_mul_left
    apply le_trans (Nat.pow_le_pow_right (by positivity : 0<2^K) (by omega : N≤22))
    exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by positivity) (LucasRoom.pcLower K))
  have one : Fintype.card (One K N) ≤ 2048*B := by
    have e := portBound (K:=K) hn (Stream.State K)
    have r := streamSize K
    unfold One B;omega
  have two : Fintype.card (Double K N) ≤ 3072*B := by
    have e := portBound (K:=K) hn (One K N)
    change Fintype.card (PC K N (One K N)) ≤ _
    unfold B at *
    omega
  have front : Fintype.card (Entry.Ctrl K N) ≤ 2054*B := by
    unfold Entry.Ctrl
    rw [Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_sum,Fintype.card_unit]
    omega
  have comp (T : Type) [Fintype T] : Fintype.card (Replay.Addr T)=3*Fintype.card T+2 := by
    unfold Replay.Addr
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
    omega
  rw [comp,comp]
  omega

end BitRace.OrbitEnd.Feed.Port

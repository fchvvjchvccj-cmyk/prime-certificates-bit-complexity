import LucasEight

/-! 只比较本组指定的地址类型。有效输入子集和其它编码不受此界限制。 -/
namespace BitRace.EF.Criterion.LucasCeiling
open Sweep MulDigit LucasSweep LucasPair LucasBridge LucasCache LucasWindowScan
open LucasFive (Old)
open LucasWatch (Small)

variable {K N H : ℕ}

theorem upper (hk : 5 ≤ K) : Fintype.card (Old K) ≤ 4194304*(2^K)^22 := by
  apply le_trans (LucasSix.relative hk)
  have hw := (LucasStop.watch_bits K hk).2
  rw [pow_add,mul_comm 4 K,pow_mul,mul_comm] at hw
  have h : 1 ≤ 2^K := by exact Nat.one_le_pow _ _ (by decide)
  have g : (2^K)^16*(2^K+1)^2*Fintype.card (Small K) ≤
      (2^K)^16*(2*2^K)^2*(512*(2^K)^4) := by
    apply Nat.mul_le_mul _ hw
    gcongr
    omega
  have mono (i : ℕ) (hi : i ≤ 22) : (2^K)^i ≤ (2^K)^22 := Nat.pow_le_pow_right h hi
  simp only [LucasLive.Payload,LucasLive.Extra,LucasLive.Phase,LucasLive.Front,LucasLive.Rear,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_option,Fintype.card_bool,
    LucasPacking.columns,LucasPacking.cores,Digit,Fintype.card_fin,bits,Look]
  rw [pow_succ 2 (3*K),mul_comm 3 K,pow_mul]
  linarith only [g,mono 21 (by decide),mono 19 (by decide),mono 18 (by decide),
    mono 17 (by decide),mono 15 (by decide),Nat.zero_le ((2^K)^22)]

theorem buffer (w : ℕ) : Fintype.card (PC Unit w) ≤ 12*2^w := by
  let f : PC Unit w → (Bool ⊕ Bool ⊕ (Bool × Buffer w) ⊕
      (Bool × Buffer w) ⊕ Unit)
    | .enter d _ => .inl d
    | .check d _ => .inr (.inl d)
    | .rd d _ c => .inr (.inr (.inl (d,c)))
    | .wr d _ c => .inr (.inr (.inr (.inl (d,c))))
    | .done _ => .inr (.inr (.inr (.inr ())))
  have hf : Function.Injective f := by intro x y; cases x <;> cases y <;> simp [f]
  apply le_trans (Fintype.card_le_of_injective f hf)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_unit]
  have h := LucasStates.buf w
  rw [pow_succ] at h
  omega

theorem pcUpper (K : ℕ) : Fintype.card (PC Unit (bits K)) ≤ 24*(2^K)^3 := by
  have h := buffer (bits K)
  rw [show 2^bits K = (2^K)^3*2 by rw [bits,pow_succ,mul_comm 3 K,pow_mul]] at h
  omega

/-- 即便只看门控前缀的全槽取值，直接驻留九列也超过旧扫描器的全部地址。 -/
theorem ninth (hk : 16 ≤ K) (hh : 9 ≤ H) :
    Fintype.card (Mode × PC (Old K) (bits K)) < Fintype.card (Slot K H) := by
  rw [Fintype.card_prod,LucasStates.pc (A := Old K),show Fintype.card Mode = 3 by decide]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (upper (by omega : 5 ≤ K)) (pcUpper K)))
  apply lt_of_lt_of_le _ (bank_size (bits K) H)
  have hb : 65536 ≤ 2^K := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  calc
    _ < 65536^2 * (2^K)^25 := by
      have z : 0 < (2^K)^25 := by positivity
      linarith only [z]
    _ ≤ (2^K)^2*(2^K)^25 := by gcongr
    _ = 2^(K*27) := by rw [← pow_add,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      have := Nat.mul_le_mul_left (bits K) hh
      unfold bits at *
      omega)

/-- 标签完整枚举两个整数时，十二列起仅扫描载荷就超额。 -/
theorem twelfth (hk : 16 ≤ K) (hn : 12 ≤ N) :
    Fintype.card (Old K) < Fintype.card (Label K N) := by
  apply lt_of_le_of_lt (upper (by omega : 5 ≤ K))
  rw [labels]
  have hb : 65536 ≤ 2^K := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  calc
    _ < 65536^2*(2^K)^22 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ (2^K)^2*(2^K)^22 := by gcongr
    _ = (2^K)^24 := by rw [← pow_add]
    _ ≤ (2^K)^(N+N) := Nat.pow_le_pow_right (by positivity) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

end BitRace.EF.Criterion.LucasCeiling

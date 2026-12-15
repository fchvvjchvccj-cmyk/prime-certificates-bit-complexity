import tools.e3.TenReject

/-! 按实际程序核算保存四种判号的全部地址，包括随判号复制的后继。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame.Peek
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open LucasCache (span)
open LucasWatch (Verdict)
variable {K N : ℕ}

def overhead (K N : ℕ) := 4 * ((9*(span K N+1)+3)*((2^K)^N*(2^K)^N) + 1)

theorem count (K N : ℕ) (S : Type) [Fintype S] :
    Fintype.card (Verdict × Addr K N S) = overhead K N + 4*Fintype.card S := by
  simp only [overhead,Addr,Aux,LucasTrie.Addr,LucasTrie.Cursor,LucasTrie.Seed,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_unit,
    show Fintype.card Verdict = 4 by simp [Verdict]]
  ring

theorem small (hn : N ≤ 12) : overhead K N ≤ 4100*(2^K)^25 := by
  have h : K < 2^K := Nat.lt_two_pow_self
  have ha : 9*(span K N+1)+3 ≤ 1024*2^K := by
    unfold span LucasSweep.bits
    have := Nat.mul_le_mul_left (3*K+1+1) hn
    omega
  have hb : (2^K)^N*(2^K)^N ≤ (2^K)^24 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  have hc := Nat.mul_le_mul ha hb
  rw [mul_assoc,← pow_succ',show 24+1=25 by rfl] at hc
  have pos : 0 < (2^K)^25 := by positivity
  unfold overhead
  omega

theorem addresses (hk : 5 ≤ K) (hn : N ≤ 12) (S : Type) [Fintype S]
    (room : Fintype.card S ≤ 42324*(2^K)^25) :
    Fintype.card (Verdict × Addr K N S) ≤
      Fintype.card ((LucasBridge.Mode × PC (LucasFive.Old K) (LucasSweep.bits K)) ⊕ S) := by
  rw [count,Fintype.card_sum]
  have := LucasNine.bank hk
  have := small (K:=K) hn
  omega

theorem panel (S : Type) [Fintype S] (room : Fintype.card S ≤ 42324*(2^16384)^25) :
    Fintype.card (Panel S) ≤
      Fintype.card ((LucasBridge.Mode × PC (LucasFive.Old 16384) (LucasSweep.bits 16384)) ⊕ S) :=
  addresses (by decide : 5 ≤ 16384) (by decide : 10 ≤ 12) S room

end BitRace.Replay.Composite.JetGate.TenFrame.Peek

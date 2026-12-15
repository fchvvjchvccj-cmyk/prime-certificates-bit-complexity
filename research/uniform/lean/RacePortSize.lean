import RacePortMachines
import LucasRoom

/-! 先给完整末乘地址上界，再计入前缀、读写、选择和编译器。
    比较对象是旧三轨扫描器的整张地址表，不主张最小状态数。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}

open LucasSweep (bits)
noncomputable abbrev P (K : ℕ) := Fintype.card (Sweep.PC Unit (bits K))

theorem montSize (K : ℕ) : Fintype.card (Mont.State K) ≤ 8*(2^K)^4 := by
  let f : Mont.State K → Bool × Fin (2^K) × Fin (2^K) × Fin (2*2^K) × Bool × Fin (2^K) :=
    fun q => (q.fresh,q.part,q.gain,q.carry,q.mark,q.prior)
  have inj : Function.Injective f := by intro q r;cases q;cases r;simp [f]
  apply le_trans (Fintype.card_le_of_injective _ inj)
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  exact le_of_eq (by ring)

theorem streamSize (K : ℕ) :
    Fintype.card (Stream.State K) ≤ 1024*((2^K)^22*P K) := by
  have hl : (2^K)^3 ≤ P K := LucasRoom.pcLower K
  have hb := LucasStates.buf (bits K)
  rw [show bits K+1 = K*3+2 by unfold bits;omega,pow_add,pow_mul] at hb
  have hm := montSize K
  have he : 1 ≤ (2^K)^3 := Nat.one_le_pow _ _ (by positivity)
  have h₁ := Nat.pow_le_pow_right (show 0<2^K by positivity) (show 4≤22 by decide)
  have h₂ : 1 ≤ (2^K)^22 := Nat.one_le_pow _ _ (by positivity)
  have h₃ : P K ≤ (2^K)^22*P K := Nat.le_mul_of_pos_left _ h₂
  have mul := Nat.mul_le_mul_right (P K) (hm.trans (Nat.mul_le_mul_left 8 h₁))
  simp only [Stream.State,Stream.Slot,Stream.Reader,Stream.Debt,Carry,Hardware.Flags,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_option,Fintype.card_fin,
    LucasStates.pc (A:=((Option (Fin 4) × Mont.State K) × (Bool × Bool)))]
  unfold P at *
  linarith only [hb,hl,he,h₃,mul]

theorem portSize (N : ℕ) (S : Type) [Fintype S] :
    Fintype.card (PC K N S) =
      (11*(span K N+1)+1)*((2^K)^N*(2^K)^N)+Fintype.card S := by
  simp only [PC,Local,LucasTrie.Addr,LucasTrie.Cursor,Seed,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_option,Fintype.card_fin,
    show Fintype.card LucasWatch.Verdict = 4 by simp [LucasWatch.Verdict]]
  ring

theorem portBound (hn : N≤12) (S : Type) [Fintype S] :
    Fintype.card (PC K N S) ≤ 1024*((2^K)^22*P K)+Fintype.card S := by
  rw [portSize]
  apply Nat.add_le_add_right
  have h : K < 2^K := Nat.lt_two_pow_self
  have ha : 11*(span K N+1)+1 ≤ 1024*2^K := by
    unfold span bits
    have := Nat.mul_le_mul_left (3*K+1+1) hn
    omega
  have hb : (2^K)^N*(2^K)^N ≤ (2^K)^24 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  apply le_trans (Nat.mul_le_mul ha hb)
  rw [mul_assoc,←pow_succ',show 24+1=22+3 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (LucasRoom.pcLower K))

end BitRace.OrbitEnd.Feed.Port

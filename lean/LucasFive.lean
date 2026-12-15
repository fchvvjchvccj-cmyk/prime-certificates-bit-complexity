import LucasLive
import LucasPacking

/-! 五列控制器和旧三列扫描器使用相同后继。单独核算装带和换帧。 -/
namespace BitRace.EF.Criterion.LucasFive

open BitRace.Replay Sweep MulDigit LucasSweep LucasPair LucasBridge
open LucasThin (Thin Stored)
open LucasWatch (Small Verdict)
open LucasStop.Controller (IOState Place)
open LucasCache (Slot span)
open LucasLive (five Payload)
open LucasPacking (cores stages)

variable {K : ℕ}

private theorem size (K : ℕ) :
    Fintype.card (Payload K) =
      let B := 2^K
      let C := 2*B^3
      let T := 2*B^2
      let A := 8*B^4
      C^3*(T*A*(4*C+(T+1)*(A+1)) +
        2*T*C*(2*B)*2*B*Fintype.card (Look K)*Fintype.card (Small K)) := by
  simp only [Payload,LucasLive.Extra,LucasLive.Phase,LucasLive.Front,LucasLive.Rear,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_option,Fintype.card_bool,
    LucasPacking.columns,cores,Digit,Fintype.card_fin,bits,Look]
  rw [pow_succ 2 (3*K),mul_comm 3 K,pow_mul]
  ring

abbrev Old (K : ℕ) := (LucasThin.two K).extend.Mem × Small K

theorem floorOld (K : ℕ) :
    512*(2^K)^16*Fintype.card (Look K)*Fintype.card (Small K) ≤ Fintype.card (Old K) := by
  change _ ≤ Fintype.card ((Col K × Stored K) × Small K)
  simp only [Stored,Fintype.card_prod,Fintype.card_sum]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (le_trans (Nat.mul_le_mul_left _ (stages K)) (Nat.le_add_right _ _)))))
  rw [LucasPacking.columns,cores,Fintype.card_bool,Fintype.card_fin,bits,pow_succ 2 (3*K),
    mul_comm 3 K,pow_mul]
  exact le_of_eq (by ring)

private theorem spare {B W L : ℕ} (hb : 32 ≤ B) (hw : 256*B^4 ≤ W) (hl : B^2 ≤ L) :
    let C := 2*B^3
    let T := 2*B^2
    let A := 8*B^4
    C^3*(T*A*(4*C+(T+1)*(A+1)) + 2*T*C*(2*B)*2*B*L*W) + 100000*B^19 ≤
      512*B^16*L*W := by
  have e : 256*B^22 ≤ B^16*L*W := by
    calc
      _ = B^16*B^2*(256*B^4) := by ring
      _ ≤ _ := by gcongr
  have h (i : ℕ) (hi : i ≤ 21) : 32*B^i ≤ B^22 := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hb).trans (by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  dsimp only
  linarith only [Nat.zero_le (B^22),e,h 21 (by decide),h 19 (by decide),h 18 (by decide),
    h 17 (by decide),h 15 (by decide)]

/-- 保留装卸、门控和清理需要的余量。 -/
theorem reserve (hk : 5 ≤ K) :
    Fintype.card (Payload K) + 100000*(2^K)^19 ≤ Fintype.card (Old K) := by
  rw [size]
  apply le_trans _ (floorOld K)
  apply spare (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  · have hw := (LucasStop.watch_bits K hk).1.le
    rw [pow_add,mul_comm 4 K,pow_mul,mul_comm] at hw
    exact hw
  · simp only [Look,Digit,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,sq]
    gcongr <;> omega

private theorem slots (K : ℕ) : Fintype.card (Slot K 5) ≤ 192*(2^K)^15 := by
  have t := LucasStates.more (A := Col K) 4
  rw [LucasPacking.columns] at t
  have h := t.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (LucasPacking.slots K)) 1)
  change Fintype.card (Slot K 5) ≤ 2^bits K * (5*(2^bits K)^4)+1 at h
  have cb : 2^bits K = 2*(2^K)^3 := by
    rw [bits,pow_succ,mul_comm 3 K,pow_mul,mul_comm]
  rw [cb] at h
  have hp : 1 ≤ (2^K)^15 := Nat.one_le_pow _ _ (by positivity)
  linarith only [h,hp]

private theorem overhead {B I U M P : ℕ} (hb : 1 ≤ B) (hm : 1 ≤ M) (hp : 1 ≤ P)
    (hi : I ≤ 2048*B^15) (hu : U ≤ 192*B^15) :
    I + 2*2*4*2*I + U*(8*B^4+4) + U*(4*P) + 4 + 3188 ≤ M*(100000*B^19*P) := by
  have h : B^15 ≤ B^19 := Nat.pow_le_pow_right hb (by decide)
  have g : 1 ≤ B^15 := Nat.one_le_pow _ _ hb
  apply le_trans _ (Nat.le_mul_of_pos_left _ hm)
  nlinarith only [hi,hu,h,g,Nat.mul_le_mul_right (B^4) hu,Nat.mul_le_mul_right P hu,
    Nat.mul_le_mul_right P h,Nat.le_mul_of_pos_right (B^19) hp]

set_option maxHeartbeats 2000000 in
theorem room (hk : 5 ≤ K) (S : Type) [Fintype S] :
    Fintype.card (Place (five K).kernel (LucasHandoff.Aux (five K).kernel S)) + 3188 ≤
    Fintype.card ((Mode × PC (Old K) (bits K)) ⊕ S) := by
  have hp : 1 ≤ Fintype.card (PC Unit (bits K)) := Fintype.card_pos_iff.mpr ⟨.done ()⟩
  have hm : 1 ≤ Fintype.card Mode := Fintype.card_pos_iff.mpr ⟨.pair⟩
  have hi : Fintype.card (Buffer (span K 5)) ≤ 2048*(2^K)^15 := by
    have h := LucasStates.buf (span K 5)
    rw [show span K 5+1 = K*15+11 by unfold span bits; omega,pow_add,pow_mul] at h
    omega
  have o := overhead (Nat.one_le_pow K 2 (by decide)) hm hp hi (slots K)
  have r := Nat.mul_le_mul_left (Fintype.card Mode)
    (Nat.mul_le_mul_right (Fintype.card (PC Unit (bits K))) (reserve hk))
  have g := LucasPacking.shrink K 5
  simp only [LucasStop.Controller.Place,LucasStop.Controller.Inner,IOState,LucasHandoff.Aux,LucasStop.Wash,LucasPhase.Driver.kernel,five,
    LucasStates.pc (A := Payload K),LucasStates.pc (A := Old K),
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,cores,
    show Fintype.card Verdict = 4 by simp [Verdict]] at o r g ⊢
  linarith only [o,r,g]

theorem full (hk : 5 ≤ K) (S : Type) [Fintype S] :
    Fintype.card (Place (five K).kernel (LucasHandoff.Aux (five K).kernel S)) ≤
    Fintype.card ((Mode × PC (Old K) (bits K)) ⊕ S) :=
  (Nat.le_add_right _ _).trans (room hk S)

theorem limits (L : ℕ) :
    (LucasCache.total 16384 5 9 L ≤ 131072^2/2 ↔ L ≤ 2426) ∧
    (LucasCache.total 16384 5 9 L ≤ 11*131072^2/20 ↔ L ≤ 2669) ∧
    (166318246 + 2064460 + L + LucasCache.total 16384 5 9 L + 1 ≤ 11453802336 + 49153 ↔
      L ≤ 3188) ∧
    (902*LucasSweep.bill 16384 9 ≤ LucasCache.total 16384 5 9 L ↔ 4059 ≤ L) := by
  rcases Nat.even_or_odd L with ⟨m,rfl⟩ | ⟨m,rfl⟩ <;> rw [LucasCache.total_eq]
  all_goals
    norm_num [LucasSweep.bill,cost,bits]
    omega

end BitRace.EF.Criterion.LucasFive

import LucasWindowScan

/-! 固定帧长时，压缩整趟轨迹后还要为装卸、门控、判号、清带和装带地址留空间。 -/
namespace BitRace.EF.Criterion.LucasRoom
open Sweep MulDigit LucasSweep LucasPair LucasBridge LucasCache LucasWindowScan
open LucasWatch (Small Verdict)
open LucasStop.Controller (IOState Place)
open LucasFive (Old)
variable {K H : ℕ}

theorem pcLower (K : ℕ) : (2^K)^3 ≤ Fintype.card (PC Unit (bits K)) := by
  let f : Col K → PC Unit (bits K) := fun c => .rd false () ⟨c.val,c.property.le⟩
  have hf : Function.Injective f := by
    intro x y h
    simp only [f,PC.rd.injEq,true_and] at h
    exact Subtype.ext (congrArg (fun b : Buffer (bits K) => b.val) h)
  have h := Fintype.card_le_of_injective f hf
  rw [LucasPacking.columns,show 2^bits K = (2^K)^3*2 by
    rw [bits,pow_succ,mul_comm 3 K,pow_mul]] at h
  omega

theorem floor (hk : 5 ≤ K) : 131072*(2^K)^22 ≤ Fintype.card (Old K) := by
  have hw := (LucasStop.watch_bits K hk).1.le
  rw [pow_add,mul_comm 4 K,pow_mul,mul_comm] at hw
  have hl : (2^K)^2 ≤ Fintype.card (Look K) := by
    simp only [Look,Digit,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,sq]
    gcongr <;> omega
  apply le_trans _ (LucasFive.floorOld K)
  calc
    _ = 512*(2^K)^16*(2^K)^2*(256*(2^K)^4) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) hw

private theorem slotBound (K : ℕ) (i : ℕ) : Fintype.card (Slot K (4+i)) ≤ (5+i)*(2^bits K)^(4+i) := by
  induction i with
  | zero => exact LucasPacking.slots K
  | succ i ih =>
    have t := LucasStates.more (A := Col K) (4+i)
    rw [LucasPacking.columns] at t
    apply le_trans t
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) 1)
    rw [← Nat.add_assoc,← Nat.add_assoc 4 i,pow_succ]
    have h : 1 ≤ (2^bits K)^(4+i)*2^bits K := Nat.succ_le_of_lt (by positivity)
    linarith only [h]

private theorem slots (K : ℕ) (hh : H ≤ 7) :
    Fintype.card (Slot K H) ≤ 1024*(2^K)^21 := by
  let f : Slot K H → Slot K 7 := fun a => ⟨a.val,a.property.trans hh⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun b : Slot K 7 => b.val) e)
  apply le_trans (Fintype.card_le_of_injective f inj)
  have h := slotBound K 3
  rw [show 2^bits K = (2^K)^3*2 by
    rw [bits,pow_succ,mul_comm 3 K,pow_mul]] at h
  apply le_trans h
  norm_num
  exact le_of_eq (by ring)

private theorem overhead {B P M U I : ℕ} (hb : 32 ≤ B) (hp : B^3 ≤ P) (hm : 1 ≤ M)
    (hu : U ≤ 1024*B^21) (hi : I ≤ 32768*B^21) :
    I+2*2*4*2*I+U*(8*B^4+4)+U*(4*P)+4+6377 ≤ M*(130892*B^22*P) := by
  have h1 : 1 ≤ B^21 := Nat.one_le_pow _ _ (by omega)
  have h2 : 32^4*B^21 ≤ B^25 := by
    rw [show (25:ℕ) = 4+21 by decide,pow_add]
    gcongr
  have h3 : B^25 ≤ B^22*P := by
    rw [show (25:ℕ) = 22+3 by decide,pow_add]
    exact Nat.mul_le_mul_left _ hp
  have h4 : B^21 ≤ B^22 := Nat.pow_le_pow_right (by omega) (by decide)
  apply le_trans _ (Nat.le_mul_of_pos_left _ hm)
  linarith only [h1,h2,h3,hi,hu,Nat.mul_le_mul_right (B^4) hu,
    Nat.mul_le_mul_right P hu,Nat.mul_le_mul_right P h4]

set_option maxHeartbeats 1800000 in
theorem room (hk : 5 ≤ K) (D : LucasPhase.Driver K) (e : Full K)
    (hh : D.len ≤ 7) (S : Type) [Fintype S] :
    Fintype.card (Place (compact D e) (LucasHandoff.Aux (compact D e) S)) + 6377 ≤
      Fintype.card ((Mode × PC (Old K) (bits K)) ⊕ S) := by
  have hm : 1 ≤ Fintype.card Mode := Fintype.card_pos_iff.mpr ⟨.pair⟩
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hi : Fintype.card (Buffer (span K D.len)) ≤ 32768*(2^K)^21 := by
    have t := LucasStates.buf (span K D.len)
    have g : span K D.len+1 ≤ 15+K*21 := by
      unfold span bits
      have := Nat.mul_le_mul_left (3*K+1+1) hh
      omega
    apply le_trans (Nat.le_of_succ_le t)
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) g
    rw [pow_add _ 15,pow_mul] at z
    exact z
  have o := overhead hb (pcLower K) hm (slots K hh) hi
  have a : Fintype.card (Token K) + 130892*(2^K)^22 ≤ Fintype.card (Old K) := by
    rw [tokens]
    apply le_trans _ (floor hk)
    have h : (2^K)^18 ≤ (2^K)^22 := Nat.pow_le_pow_right (by positivity) (by decide)
    omega
  have r := Nat.mul_le_mul_left (Fintype.card Mode)
    (Nat.mul_le_mul_right (Fintype.card (PC Unit (bits K))) a)
  have g := LucasPacking.shrink K D.len
  simp only [LucasStop.Controller.Place,LucasStop.Controller.Inner,IOState,LucasHandoff.Aux,LucasStop.Wash,
    compact,window,LucasStates.pc (A := Token K),LucasStates.pc (A := Old K),
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,LucasPacking.cores,
    show Fintype.card Verdict = 4 by simp [Verdict]] at o r g ⊢
  linarith only [o,r,g]

private theorem cleanBound (K H : ℕ) :
    Fintype.card (LucasHandoff.Clean K H) ≤ (H+1)*((2^K)^2)^H := by
  induction H with
  | zero =>
    rw [pow_zero,mul_one]
    apply Fintype.card_le_one_iff.mpr
    intro a b
    apply Subtype.ext
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero a.property),
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero b.property)]
  | succ h ih =>
    have t := LucasStates.more (A := Digit K × Digit K) h
    rw [Fintype.card_prod,show Fintype.card (Digit K) = 2^K by simp [Digit],← sq] at t
    apply le_trans t
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) 1)
    rw [pow_succ _ h]
    have h1 : 1 ≤ ((2^K)^2)^h*(2^K)^2 := Nat.succ_le_of_lt (by positivity)
    linarith only [h1]

private theorem costEight {B P M U I C : ℕ} (hb : 64 ≤ B) (hp : B^3 ≤ P) (hm : 1 ≤ M)
    (hu : U ≤ 2304*B^24) (hi : I ≤ 131072*B^24) (hc : C ≤ 9*B^16) :
    I+2*2*4*2*I+U*(B+4)+C*(4*P)+4+12754 ≤ M*(130808*B^22*P) := by
  have h1 : 1 ≤ B^24 := Nat.one_le_pow _ _ (by omega)
  have h2 : 64*B^24 ≤ B^25 := by rw [pow_succ _ 24,mul_comm]; gcongr
  have h3 : B^25 ≤ B^22*P := by
    rw [show (25:ℕ) = 22+3 by decide,pow_add]
    exact Nat.mul_le_mul_left _ hp
  have h4 : B^16 ≤ B^22 := Nat.pow_le_pow_right (by omega) (by decide)
  apply le_trans _ (Nat.le_mul_of_pos_left _ hm)
  linarith only [h1,h2,h3,hi,hu,Nat.mul_le_mul_right B hu,
    Nat.mul_le_mul_right P hc,Nat.mul_le_mul_right P h4]

set_option maxHeartbeats 1800000 in
/-- 完整八列控制器的地址界，另给装带留出 12754 个位置。 -/
theorem roomEight {N : ℕ} [NeZero N] (hk : 6 ≤ K) (hn : N ≤ 11)
    (D : LucasPhase.Driver K) (e : Full K) (hh : D.len = 8) (S : Type) [Fintype S] :
    Fintype.card (Place (window N D e) (LucasHandoff.Aux (window N D e) S)) + 12754 ≤
      Fintype.card ((Mode × PC (Old K) (bits K)) ⊕ S) := by
  have hm : 1 ≤ Fintype.card Mode := Fintype.card_pos_iff.mpr ⟨.pair⟩
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hi : Fintype.card (Buffer (span K 8)) ≤ 131072*(2^K)^24 := by
    have t := LucasStates.buf (span K 8)
    rw [show span K 8+1 = 17+K*24 by unfold span bits; omega,pow_add,pow_mul] at t
    exact Nat.le_of_succ_le t
  have hu : Fintype.card (Slot K 8) ≤ 2304*(2^K)^24 := by
    have t := slotBound K 4
    rw [show 2^bits K = (2^K)^3*2 by rw [bits,pow_succ,mul_comm 3 K,pow_mul]] at t
    apply le_trans t
    norm_num
    exact le_of_eq (by ring)
  have hc := cleanBound K 8
  rw [← pow_mul] at hc
  have o := costEight hb (pcLower K) hm hu hi hc
  have a : Fintype.card (Label K N) + 130808*(2^K)^22 ≤ Fintype.card (Old K) := by
    rw [labels]
    apply le_trans _ (floor (by omega : 5 ≤ K))
    have h : 2*N*(N+1)*(2^K)^(N+N) ≤ 2*11*(11+1)*(2^K)^22 := by
      gcongr
      omega
    omega
  have r := Nat.mul_le_mul_left (Fintype.card Mode)
    (Nat.mul_le_mul_right (Fintype.card (PC Unit (bits K))) a)
  simp only [LucasStop.Controller.Place,LucasStop.Controller.Inner,IOState,LucasHandoff.Aux,LucasStop.Wash,
    hh,LucasStates.pc (A := Label K N),LucasStates.pc (A := Old K),
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    show Fintype.card (Digit K) = 2^K by simp [Digit],
    show Fintype.card Verdict = 4 by simp [Verdict]] at o r ⊢
  linarith only [o,r]

end BitRace.EF.Criterion.LucasRoom

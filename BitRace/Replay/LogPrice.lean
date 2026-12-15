import BitRace.Replay.LogGrid

/-! 逐步费用与固定前端时限。用二进制位数的三次式单列计数和发币，另加输出长度。 -/

namespace BitRace.Focus.Sample
open Replay EF.Criterion.Sweep

open Dispatch
variable {C s b K M : ℕ} {F : Rewrite K}

theorem bill_exact (C s : ℕ) :
    3*bill C s = (2*s+13+6*C)*s*(s+1)+21*s+30 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [bill,stretch]
    nlinarith only [ih]

theorem cube (hs : 17 ≤ s) : 20*(s+1)^3 ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2]
    have m := Nat.mul_le_mul_right s hs
    have g := Nat.mul_le_mul_right (s^2) hs
    nlinarith

theorem logarithm (hb : 131072 ≤ b) : 18 ≤ b.size ∧ 20*b.size^3 ≤ b := by
  have h : 17 < b.size := Nat.lt_size.mpr hb
  have m := cube (show 17 ≤ b.size-1 by omega)
  rw [Nat.sub_add_cancel (by omega)] at m
  exact ⟨h,m.trans (Nat.lt_size.mp (by omega))⟩

theorem charges (hc : C ≤ 32) (hs : 18 ≤ s) :
    2*s+7+bill C s ≤ 20*s^3 ∧ 8*(amount C s+4) ≤ 20*s^3 := by
  have eq := bill_exact C s
  have m := Nat.mul_le_mul_right s hs
  have g := Nat.mul_le_mul_right (s^2) hs
  have l := Nat.mul_le_mul_right (s*(s+1)) hc
  unfold amount
  constructor <;> nlinarith

theorem small (hc : C ≤ 32) (hb : 131072 ≤ b) :
    fee C b ≤ 11*b ∧ 8*(width C b+4) ≤ b := by
  obtain ⟨h,u⟩ := logarithm hb
  obtain ⟨g,j⟩ := charges hc h
  have m := passes_exact b
  unfold fee width
  omega

theorem lengths (hc : C ≤ 32) : Engine.Lengths (width C) := by
  intro b
  have h : b.size ≤ b := Nat.size_le.mpr (Nat.lt_two_pow_self)
  have m : C*b.size*(b.size+1) ≤ 32*b*(b+1) := by gcongr
  unfold width amount budget
  exact ⟨by omega, by nlinarith⟩

theorem fits (hc : C ≤ 32) (lo : 0 < C) (hs : 131072 ≤ M) (hf : F.need ≤ 18) :
    Fits F M (width C) := by
  intro b hb
  have h := (small hc (hs.trans hb)).2
  have g := (logarithm (hs.trans hb)).1
  have l : 1*18*(18+1) ≤ C*b.size*(b.size+1) := by gcongr; omega
  unfold width amount at *
  omega

theorem rent (hc : C ≤ 32) (hk : 16384 ≤ K) (hm : 8*K ≤ M) :
    Engine.Fixed K M (width C) (fee C) := by
  intro b hb
  obtain ⟨f,w⟩ := small hc (show 131072 ≤ b by omega)
  have m := Engine.pack_mono (show width C b ≤ WordScan.width b by
    unfold WordScan.width; omega) K b
  have cap := tight hk (hm.trans hb)
  have eq := Engine.pack_eq K b
  have hv := CM.two_sq_lt_three_V (by omega : 2048 ≤ b)
  have h : 2048*b ≤ b^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  constructor <;> omega

end BitRace.Focus.Sample

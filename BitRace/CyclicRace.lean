import BitRace.Replay.CycInit

/-! Connect the three-track cyclic checker to the exact signed
convolution used by Shift. A valid checked target is the packed
vector of actual cyclic coefficients. -/
namespace BitRace.PowerClass.Shift.Cyclic
open EF.Criterion EF.Criterion.Sweep BitRace.Machines Packed
variable {K N h w L z : ℕ} [NeZero h]

theorem wrapped (e : Cell K ≃ Column (span K)) (hk : 0<K) (len : 2≤N)
    (align : w*h=K*N)
    (x y : ZMod h → ℕ) (sx : ∀ i, x i ≤ L) (sy : ∀ i, y i ≤ L)
    (big : h*L^2+1<2^w) (cap : z<(2^K)^N-1) (u a b : Bits) :
    Trace (code e) (decide (pack (2^w) (cyc x y)=z)) (.enter false (boot K)) u
      (stack (strip e N (pack (2^w) x) (pack (2^w) y) ((2^K)^N-1-z) 1) a) b
      (fee K N) 0 := by
  have eq : (2^w)^h = (2^K)^N := by rw [← pow_mul,align,pow_mul]
  have short : L<2^w := by
    have := Nat.le_mul_of_pos_left (L^2) (NeZero.pos h)
    have := Nat.le_self_pow (by decide : 2 ≠ 0) L
    omega
  have lo := (Packed.small x (fun i => (sx i).trans_lt short)).trans_eq eq
  have hi := (Packed.small y (fun i => (sy i).trans_lt short)).trans_eq eq
  have trace := Cyclic.check e hk len lo hi cap u a b
  have match' := precise x y sx sy big
  rw [eq] at match'
  dsimp only at trace
  rwa [match'] at trace

theorem first :
    fee 16384 117 = 2737485045 ∧ fee 16384 153 = 4662749061 ∧
    fee 16384 207 = 8506198845 ∧ fee 16384 234 = 10857922929 ∧
    fee 16384 243 = 11705534541 := by decide +kernel

theorem savings :
    4*fee 16384 117 < MulDigit.steps 16384 (columns 16384 13 131087) ∧
    Focus.Sample.common 0 16384 131072 + fee 16384 234 < CM.V 131072 ∧
    CM.V 131072 < Focus.Sample.common 0 16384 131072 + fee 16384 243 := by
  have front : Focus.Sample.generated 0 16384 131072 = 158328379 := Brief.tiny_words.2.2.1
  rw [Focus.Sample.generated,Brief.one] at front
  rw [first.1,border.1,border.2.1,border.2.2.2.2,first.2.2.2.1,first.2.2.2.2]
  omega

end BitRace.PowerClass.Shift.Cyclic

import BitRace.Replay.PackRaw

/-! Exact charge for the existing fixed-width two-stack product
checker. Both accepted and forged in-range products incur it. -/
namespace BitRace.PowerClass.Shift.Packed
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit BitRace.Machines
variable {K h w j b : ℕ}

def columns (K h w : ℕ) := (2*(w*h)+K-1)/K

theorem range_ok (hk : 0 < K) : 2*(w*h) ≤ K * columns K h w := by
  have e := Nat.mod_add_div (2*(w*h)+K-1) K
  have r := Nat.mod_lt (2*(w*h)+K-1) hk
  unfold columns
  omega

theorem count_min (hk : 0 < K) (fit : 2*(w*h) ≤ K*j) : columns K h w ≤ j := by
  apply Nat.le_of_lt_succ
  rw [columns,Nat.div_lt_iff_lt_mul hk,Nat.succ_mul j K,mul_comm j K]
  omega

theorem exact (e : Lane K ≃ Column (MulDigit.width K)) [NeZero h]
    (x y : ZMod h → ℕ) (w : ℕ) (hk : 0 < K) (hw : 0 < w)
    (sx : ∀ i, x i < 2^w) (sy : ∀ i, y i < 2^w)
    (z : ℕ) (hz : z < (2^K)^(columns K h w)) (u a b : Bits) :
    let j := columns K h w
    let X := pack (2^w) x
    let Y := pack (2^w) y
    Trace (MulDigit.machine e) (decide (X*Y=z)) (MulDigit.start K)
      u (stack (rows e j X Y z 0 1) a) b ((16*K+8)*j^2+4*j+1) 0 := by
  have fit := range_ok (w:=w) (h:=h) hk
  have hp : 0 < h := NeZero.pos _
  have pos : 0 < columns K h w := Nat.pos_of_mul_pos_left
    ((by positivity : 0 < 2*(w*h)).trans_le fit)
  dsimp only
  rw [← MulDigit.exact_steps]
  apply MulDigit.check_product _ _ _ _ pos _ hz
  have bound := Nat.mul_lt_mul_of_lt_of_le (small x sx) (small y sy).le
    (by positivity : 0 < (2^w)^h)
  rw [← pow_two,← pow_mul,← pow_mul,← mul_assoc w h 2,mul_comm (w*h) 2] at bound
  rw [← pow_mul]
  exact bound.trans_le (Nat.pow_le_pow_right (by decide) fit)

theorem necessary (cost : MulDigit.steps K j ≤ b^2 + b) (hb : 1 ≤ b)
    (hk : 0 < K) (fit : 2*(b*h) ≤ K*j) : 32*h^2 < K := by
  rw [MulDigit.exact_steps] at cost
  have ratio : 16*K*j^2 < 2*b^2 := by nlinarith
  have right := Nat.mul_lt_mul_of_pos_left ratio hk
  have bound := Nat.pow_le_pow_left fit 2
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2*b^2))
  nlinarith

theorem step_mono {i j K : ℕ} (le : i ≤ j) : MulDigit.steps K i ≤ MulDigit.steps K j := by
  rw [MulDigit.exact_steps,MulDigit.exact_steps]
  gcongr

theorem border :
    columns 16384 13 131087 = 209 ∧ MulDigit.steps 16384 209 = 11451062349 ∧
    columns 16384 11 131087 = 177 ∧ MulDigit.steps 16384 177 = 8212960717 ∧
    CM.V 131072 = 11453802336 := by decide +kernel

theorem too_wide (hi : 13 ≤ h) (hw : 131072 < w) :
    CM.V 131072+131072 <
      Focus.Sample.common 0 16384 131072 + MulDigit.steps 16384 (columns 16384 h w) := by
  have lo : 209 ≤ columns 16384 h w := by
    have big := Nat.mul_le_mul hw hi
    have fit := range_ok (w:=w) (h:=h) (by decide : 0 < 16384)
    omega
  have more := step_mono (K:=16384) lo
  rw [border.2.1] at more
  have front : Focus.Sample.generated 0 16384 131072 = 158328379 := Brief.tiny_words.2.2.1
  rw [Focus.Sample.generated,Brief.one] at front
  rw [border.2.2.2.2]
  omega

open Focus
variable {M n c : ℕ} {S : Type}
  {e : Lane 16384 ≃ Column (MulDigit.width 16384)} {d : Mont.Ext 16384}

theorem no_due (T : Engine e d (Brief.keep 16384) M (Sample.width 0) S)
    (sz : n.size = 131072) (low : c ≤ n.size) (hi : 13 ≤ h) (hw : 131072 < w)
    (z : Bits) (hit : Focus.live (Brief.keep 16384) M (Sample.width 0) n z)
    (call : MulDigit.steps 16384 (columns 16384 h w) ≤ T.steps n z + 1) :
    ¬ T.Due (Sample.fee 0) n c := by
  intro ok
  have side := ok z hit
  change Sample.common 0 16384 n.size + T.steps n z + 1 ≤ CM.V n.size+c at side
  rw [sz] at side low
  exact (too_wide hi hw).not_ge (by omega)

end BitRace.PowerClass.Shift.Packed

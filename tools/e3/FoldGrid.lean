import tools.e3.FoldMix
import tools.e3.CrushPacket
import RecoverLoss
import RecoverMean
namespace BitRace.Fold
open BitRace.Crush

set_option exponentiation.threshold 150000
set_option maxRecDepth 4096
theorem height {l : ℕ} (start : l≤172) :
    33^33*2^528*(2^(769-l))^56*(2^(l+4))^650 < ((2:ℕ)^141)^1056 := by
  have bound : 33^33 * (2:ℕ)^528 < 2^695 := by decide
  calc
    _ < 2^695*(2^(769-l))^56*(2^(l+4))^650 :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right bound (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem finish910 {n C t z : ℕ} (big : 2^909≤n) (small : n<2^910)
    (_cb : 2^768≤C) (hi : C<2^769) (ac : n=1+2^141*C) (aux : C=1+2^141*t)
    (main : (3:ZMod n)^((n-1)/2)= -1) (miss : (3:ZMod n)^C≠3)
    (neg : (3:ZMod C)^((C-1)/2)= -1)
    (digits : t=1+2^140+2^141*2^140+(2^141)^2*z)
    (pack : ∀ i : ℕ, 35 ≤ i → i < 44 → PacketA C (2^141) 32 7 769 4 i 1 1) :
    n.Prime := by
  have co : C.Coprime (2^141) := by
    rw [aux]
    exact (Nat.coprime_add_mul_left_left _ _ _).mpr (by simp)
  apply gate (t:=t) (B:=2^176) (θ:=1+2^140) (m:=2^140) (z:=z) (j:=141)
    (by omega) (by omega) (by decide) ac aux main miss neg _ _ _ (by decide)
    (by decide) (by decide) digits
  · intro e ee ec en
    by_contra! low
    have d : 2^141 ∣ e-1 := (Nat.modEq_iff_dvd' ee.le).mp en.symm
    have el := Nat.le_of_dvd (by omega : 0<e-1) d
    obtain ⟨y,ey⟩ := ec
    have hy : 0<y := Nat.pos_of_ne_zero (by intro v;rw [v,mul_zero] at ey;omega)
    obtain ⟨i,_,_,l,h,b,_⟩ := LatticeEnd.window hi ey (by omega) hy
      (by decide : 0<4) (by decide : 769≤193*4)
    have i1 : 35 ≤ i := by
      by_contra! t
      have := Nat.pow_le_pow_right (n:=2) (by decide) (show (i+1)*4≤140 by omega)
      omega
    have i2 : i < 44 := by
      by_contra! t
      have := Nat.pow_le_pow_right (n:=2) (by decide) (show 176 ≤ i*4 by omega)
      omega
    let w := pack i i1 i2
    have v := CubicGate.Actual.Parts.translateW (h:=32)
      (P:=fun z => CubicGate.Actual.Parts.polyW 32 7 w.a C z)
      (by simpa only [Nat.cast_one] using w.expand) w.divides en
    have root := CubicGate.Actual.Parts.captureW (h:=32) (t:=7) (a:=w.a) co ey h.le b v w.height
    exact w.check e (w.roots e (by omega) root) l h ee (by simp;omega) en ⟨y,ey⟩
  · omega
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small.le 2)).trans (by decide)
end BitRace.Fold

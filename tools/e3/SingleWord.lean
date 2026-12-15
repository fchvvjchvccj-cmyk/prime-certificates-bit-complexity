import tools.e3.SingleFamily
import tools.e3.LiveReuse

/-! 不改变实际编码。每个首列门禁值都可由带小系数的三幂命中。 -/
namespace BitRace.Replay.Composite.SingleLate

open BitRace.PlusTrace.EuclidStrip
open BitRace.ShortOrder BitRace.Marked.MontGuard BitRace.EF.Criterion LiveReuse

variable {t i c m d : ℕ}

def scale (t : ℕ) := 81*3^(3*t)

private theorem lift8 (c t : ℕ) :
    (c*scale t)^8 = (c*81)^8*(3^(8*t))^3 := by
  rw [scale,← mul_assoc,mul_pow,← pow_mul,← pow_mul,show 3*t*8 = 8*t*3 by ring]

private theorem little {a b : ℕ} (h : a^8 < b^8) : a < b :=
  lt_of_not_ge fun e => h.not_ge (Nat.pow_le_pow_left e _)

theorem window (h : Period t) :
    400*scale t < 2^(WordScan.width (input t).size+3) ∧
    2^(WordScan.width (input t).size+3) < 1200*scale t := by
  let b := (input t).size
  let Z := 3^(8*t)
  have hp : 0 < Z := by unfold Z;positivity
  have bl : 4358144962*Z ≤ 2^b := by
    have hh : 4358144962*Z+1 < 2^b := Nat.lt_size_self (input t)
    omega
  have ht := h.large
  have bu : 2^b ≤ 8716289926*Z := by
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) ht
    have hn : 2^(b-1) ≤ 4358144962*Z+1 := Nat.lt_size.mp (by omega : b-1 < b)
    rw [show 2^b = 2^(b-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hb]]
    omega
  constructor
  · apply little
    rw [← pow_mul (2:ℕ) _ 8,lift8]
    calc
      (400*81)^8*Z^3 < (2^25*4358144962^3)*Z^3 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2^25*(4358144962*Z)^3 := by rw [mul_pow,mul_assoc]
      _ ≤ 2^25*(2^b)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bl _)
      _ ≤ 2^((WordScan.width (input t).size+3)*8) := by
        rw [← pow_mul,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        unfold WordScan.width b
        omega
  · apply little
    rw [← pow_mul (2:ℕ) _ 8,lift8]
    calc
      2^((WordScan.width (input t).size+3)*8) ≤ 2^32*(2^b)^3 := by
        rw [← pow_mul,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        unfold WordScan.width b
        omega
      _ ≤ 2^32*(8716289926*Z)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bu _)
      _ = (2^32*8716289926^3)*Z^3 := by rw [mul_pow,mul_assoc]
      _ < (1200*81)^8*Z^3 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

theorem select (h : Period t) (hi : i < 8) :
    ∃ (c : ℕ) (z : BitRace.Bits), 400 < c ∧ c ≤ 1327 ∧
      z.length = WordScan.width (input t).size ∧ Marked.base z = c*scale t ∧
      Marked.base z%64/8 = i := by
  let w := WordScan.width (input t).size
  let T := 2^(w+3)
  let Y := scale t
  let r := (49*(8*i+3))%64
  let c := 64*(T/Y/64+1)+r
  have pos : 0 < Y := by unfold Y scale;positivity
  obtain ⟨lo,up⟩ := window h
  have low : 400 ≤ T/Y := (Nat.le_div_iff_mul_le pos).mpr lo.le
  have high : T/Y < 1200 := (Nat.div_lt_iff_lt_mul pos).mpr up
  have hr : r < 64 := Nat.mod_lt _ (by decide)
  have hc : T/Y < c ∧ c ≤ 1327 ∧ c+1 ≤ 2*(T/Y) := by unfold c;omega
  have left : T < c*Y := (Nat.div_lt_iff_lt_mul pos).mp hc.1
  have right : c*Y < 2*T := by
    have hh := Nat.mul_le_mul_right Y hc.2.2
    rw [add_mul,one_mul,mul_assoc] at hh
    have := Nat.div_mul_le_self T Y
    omega
  have modc : c ≡ r [MOD 64] := by unfold Nat.ModEq c;omega
  have modY : Y ≡ 17 [MOD 64] :=
    (h.pow (m:=64) (by decide) (by decide) (by decide) 3).mul_left 81
  have hd : c*Y%64 = 8*i+3 := Eq.trans ((modc.mul modY).trans
    (show r*17 ≡ 8*i+3 [MOD 64] by unfold r;interval_cases i <;> decide))
    (Nat.mod_eq_of_lt (by omega))
  have ht : T = 2^w*8 := by unfold T;rw [pow_add];rfl
  obtain ⟨z,hz,hy⟩ := encode (a:=c*Y/8) (w:=w) (by omega) (by rw [pow_succ];omega)
  have hx : Marked.base z = c*Y := by rw [Marked.base,hy];omega
  exact ⟨c,z,by omega,hc.2.1,hz,hx,by rw [hx,hd];omega⟩

end BitRace.Replay.Composite.SingleLate

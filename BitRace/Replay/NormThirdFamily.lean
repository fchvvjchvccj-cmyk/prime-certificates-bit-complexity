import BitRace.Replay.NormThirdUnit

/-! j=16+18t 时在同一输入上得到三个半阶，分数的共同参数仍为 9。 -/
namespace BitRace.NormOrbit.Third

theorem estimates (t : ℕ) :
    37*oddPart (base t)^2 ≤ evenPart (base t)^2 ∧
    64*base t^8 ≤ value t ∧ value t < 128*base t^8 := by
  have lo : 256 ≤ base t := Nat.pow_le_pow_right (by decide : 0<2)
    (by unfold depth;omega : 8≤depth t)
  unfold value candidate
  generalize base t = x at *
  have a := Nat.mul_le_mul_right x lo
  have b := Nat.mul_le_mul_right (x^2) lo
  have c := Nat.mul_le_mul_right (x^3) lo
  have pos : 0<x^8 := by positivity
  have upper : evenPart x ≤ 10*x^4 := by unfold evenPart;nlinarith
  have lower : 9*x^4 ≤ evenPart x := by unfold evenPart;omega
  have small : 2*oddPart x ≤ x^4 := by unfold oddPart;nlinarith
  have bound : 64*x^8+37*oddPart x^2 ≤ evenPart x^2 := by
    nlinarith only [Nat.pow_le_pow_left lower 2,Nat.pow_le_pow_left small 2,pos]
  have strict : evenPart x^2 < 128*x^8 := by
    nlinarith only [Nat.pow_le_pow_left upper 2,pos]
  omega

theorem size (t : ℕ) : (value t).size=8*depth t+7 := by
  obtain ⟨_,lo,hi⟩ := estimates t
  rw [base,←pow_mul,mul_comm (depth t) 8,mul_comm 64,show (64:ℕ)=2^6 by decide,←pow_add] at lo
  rw [base,←pow_mul,mul_comm (depth t) 8,mul_comm 128,show (128:ℕ)=2^7 by decide,←pow_add] at hi
  exact le_antisymm (Nat.size_le.mpr hi) (Nat.lt_size.mpr lo)

theorem reduce (t h : ℕ) (one : (4:ZMod h)^18=1) :
    (value t:ZMod h)=(value 0:ZMod h) := by
  have eq (k : ℕ) : (value k:ZMod h) =
      (9*((4:ZMod h)^16)^2+2011*4^16+12803)^2 - 37*(4*4^16*(18*4^16+679)^2) := by
    have g := congrArg (Nat.cast : ℕ → ZMod h) (square k)
    rw [depth,pow_add,pow_mul] at g
    simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at g
    rw [one,one_pow,mul_one] at g
    rw [value,candidate,Nat.cast_sub (estimates k).1,evenPart,oddPart,
      show base k ^ 4=(base k ^ 2)^2 by ring]
    push_cast
    rw [mul_pow,mul_pow,g]
    ring
  rw [eq,eq]

theorem cop (t : ℕ) : Nat.Coprime 12 (value t) := by
  have p : Odd (value t) := by
    have ev : 2 ∣ base t := dvd_pow_self _ (by unfold depth;omega)
    obtain ⟨x,hx⟩ := ev
    have mod2 : (value t:ZMod 2)=1 := by
      rw [value,candidate,Nat.cast_sub (estimates t).1,evenPart,oddPart,hx]
      push_cast
      rw [show (2:ZMod 2)=0 by decide]
      norm_num
      decide
    apply Nat.odd_iff.mpr
    simpa [show (1:ZMod 2).val=1 by decide] using congrArg ZMod.val mod2
  have cop3 : Nat.Coprime 3 (value t) := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    rw [← ZMod.natCast_eq_zero_iff,reduce t 3 (by decide)]
    decide +kernel
  exact ((Nat.coprime_two_left.mpr p).pow_left 2).mul_left cop3

theorem seven (t : ℕ) : IsPrimitiveRoot (value t:ZMod 7) 3 := by
  rw [reduce t 7 (by decide),show (value 0:ZMod 7)=2 by decide +kernel,IsPrimitiveRoot.iff (by decide)]
  exact ⟨by decide,by intro i lo hi;interval_cases i <;> decide⟩

theorem nineteen (t : ℕ) : IsPrimitiveRoot (value t:ZMod 19) 9 := by
  rw [reduce t 19 (by decide),show (value 0:ZMod 19)=17 by decide +kernel,IsPrimitiveRoot.iff (by decide)]
  exact ⟨by decide,by intro i lo hi;interval_cases i <;> decide⟩

theorem thirtySeven (t : ℕ) : IsPrimitiveRoot (value t:ZMod 37) 18 := by
  rw [reduce t 37 (by decide),show (value 0:ZMod 37)=3 by decide +kernel,IsPrimitiveRoot.iff (by decide)]
  exact ⟨by decide,by intro i lo hi;interval_cases i <;> decide⟩

theorem result (t : ℕ) : Twin.Orbit (value t) 7 ∧ Twin.Orbit (value t) 19 ∧
    Twin.Orbit (value t) 37 := by
  have cp := cop t
  have odd := Nat.coprime_two_left.mp (cp.of_dvd_left (by decide : 2 ∣ 12))
  let : NeZero (value t) := ⟨by have := Nat.odd_iff.mp odd;omega⟩
  have pos := (estimates t).1
  exact orbits odd cp (unit t odd pos) (dvd_refl _) pos (seven t) (nineteen t) (thirtySeven t)

end BitRace.NormOrbit.Third

import BitRace.Replay.StretchBladeGate

/-! The first mismatch test collapses to a constant unless the
modulus is one in the low block. Outside that exceptional class,
a single residue sweep suffices for the exact same rejection set. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Fast
open Wheel Fork

variable {K J n : ℕ}

def codeWidth (K : ℕ) := 209*2^K
instance (K : ℕ) : NeZero (codeWidth K) := ⟨by unfold codeWidth;positivity⟩

def late (r : ZMod (codeWidth K)) := decide (r.val%2^K=1)
def smallDiv (r : ZMod (codeWidth K)) := decide (r.val%19=0)
def factor (r : ZMod (codeWidth K)) : ZMod 11 := r.val

theorem low_mod (K n : ℕ) :
    late (n : ZMod (codeWidth K))=decide (n%2^K=1) := by
  rw [late,ZMod.val_natCast,Nat.mod_mod_of_dvd _ (show 2^K∣codeWidth K from dvd_mul_left _ _)]

theorem low_div (K n : ℕ) :
    smallDiv (n : ZMod (codeWidth K))=decide (19∣n) := by
  have d : 19∣codeWidth K := dvd_mul_of_dvd_left (by decide : 19∣209) _
  rw [smallDiv,ZMod.val_natCast,Nat.mod_mod_of_dvd _ d]
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,Nat.dvd_iff_mod_eq_zero])

theorem low_fac (K n : ℕ) : factor (n : ZMod (codeWidth K))=(n : ZMod 11) := by
  have d : 11∣codeWidth K := dvd_mul_of_dvd_left (by decide : 11∣209) _
  apply ZMod.val_injective
  rw [factor,ZMod.val_natCast,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_mod_of_dvd _ d]

theorem radix_one (hj : 0<J) (h : n%2^K≠1) :
    Seek.seed K J n true=1 := by
  cases J with
  | zero => omega
  | succ j => simp [Seek.seed,h]

theorem all_ones (j : ℕ) : Seek.total 1 j=j := by
  simp [Seek.total]

theorem no_wide [NeZero n] (ho : Odd n) (largeN : 209<n) (hj : 0<J)
    (h : n%2^K≠1) : Tunnel.signal K J n=false := by
  have no : Atlas.hit K J ((1:ℕ):ZMod n) large=false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    rw [hit_dvd ho,all_ones,payload.2.1] at ht
    exact Nat.not_dvd_of_pos_of_lt (by decide) largeN ht
  unfold Tunnel.signal Fork.test
  rw [radix_one hj h]
  simp only [Fork.reject,no,Bool.and_false]

theorem small_dvd [NeZero n] (ho : Odd n) (largeN : 209<n) (hj : 0<J)
    (h : n%2^K≠1) : Blade.signal K J n = decide (19∣n) := by
  apply Bool.eq_iff_iff.mpr
  rw [Blade.signal,splits ho,radix_one hj h,all_ones,payload.1,decide_eq_true_eq]
  have d := Nat.gcd_dvd_right n 19
  have t := (Nat.dvd_prime (show Nat.Prime 19 by decide)).mp d
  refine ⟨fun p => ?_,fun m => ?_⟩
  · have eq : Nat.gcd n 19=19 := by omega
    rw [← eq]
    exact Nat.gcd_dvd_left _ _
  · rw [Nat.gcd_eq_right m]
    omega

end BitRace.PowerClass.Stretch.Sparse.Descend.Fast

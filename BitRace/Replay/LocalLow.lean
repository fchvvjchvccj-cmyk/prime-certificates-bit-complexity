import BitRace.Replay.LocalHead

/-! The quotient digit is recovered by one multiplication by
a fixed-width inverse, even if n has zero divisors modulo n. -/
namespace BitRace.PowerClass.Shift.Packed.LocalTest
open EF.Criterion.MulDigit
variable {K n x y q : ℕ}

noncomputable def first (A x y n : Digit K) : Digit K :=
  let z : ZMod (2^K) := (x.val + A.val*n.val - y.val) * (n.val:ZMod (2^K))⁻¹
  ⟨z.val,ZMod.val_lt z⟩

theorem determined (A : Digit K) (odd : Odd n) (small : q < 2^K)
    (eq : x+A.val*n=y+q*n) :
    (first A (digit K x) (digit K y) (digit K n)).val=q := by
  have cp : n.Coprime (2^K) := (Nat.coprime_two_right.mpr odd).pow_right K
  have unit : (n:ZMod (2^K))*(n:ZMod (2^K))⁻¹=1 := by
    have e := ZMod.mul_val_inv cp
    rwa [ZMod.natCast_zmod_val] at e
  have r := congrArg (Nat.cast : ℕ → ZMod (2^K)) eq
  simp only [Nat.cast_add,Nat.cast_mul] at r
  have swap : (x:ZMod (2^K))+A.val*n-y=(q:ZMod (2^K))*n := by rw [r];ring
  simp only [first,digit,ZMod.natCast_mod,swap,mul_assoc,unit,mul_one,
    ZMod.val_natCast_of_lt small]

theorem exact_iff (A : Digit K) (odd : Odd n) (cap : 2*A.val < 2^K)
    (hx : x ≤ A.val*n) (hy : y ≤ A.val*n) :
    x ≡ y [MOD n] ↔
      x+A.val*n=y+(first A (digit K x) (digit K y) (digit K n)).val*n := by
  have high : 0 < n := odd.pos
  constructor
  · intro hit
    obtain ⟨k,hk,e⟩ := (lift high hx hy).mp hit
    rw [determined A odd (hk.trans_lt cap) e,e]
  · intro yes
    have e := congrArg (·%n) yes
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_right] using e

end BitRace.PowerClass.Shift.Packed.LocalTest

import BitRace.Replay.PackRaw

/-! A uniform bias turns signed coefficients of sum zero into
nonnegative digits. Its effect on every slot is a single constant.
The input modulus is unrestricted. -/
namespace BitRace.PowerClass.Shift.Packed
open Finset
variable {n h U B : ℕ} [NeZero h]

def centred (n U : ℕ) (x : ZMod h → ℕ) (i : ZMod h) : ZMod n := (x i:ZMod n) - U

def Flat (U : ℕ) (x : ZMod h → ℕ) := (∀ i, x i ≤ 2*U) ∧ ∑ i, x i=h*U

theorem correct (x y : ZMod h → ℕ) (a : Flat U x) (b : Flat U y)
    (j : ZMod h) :
    cyc (centred n U x) (centred n U y) j = ((cyc x y j:ℕ):ZMod n) - ↑(h*U^2:ℕ) := by
  have eq : ∑ i, y (j-i) = h*U := (Equiv.sum_comp (Equiv.subLeft j) y).trans b.2
  have sy := congrArg (Nat.cast : ℕ → ZMod n) eq
  have sx := congrArg (Nat.cast : ℕ → ZMod n) a.2
  simp only [Nat.cast_sum,Nat.cast_mul] at sx sy
  unfold cyc centred
  simp only [sub_mul,mul_sub,sum_sub_distrib,← mul_sum,← sum_mul,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  rw [sx,sy]
  ring

def residue (n h U B z : ℕ) (j : ZMod h) :=
  slot B (z % (B^h-1)) j.val % n = h*U^2 % n

theorem compare (x y : ZMod h → ℕ) (a : Flat U x) (b : Flat U y)
    (big : h*(2*U)^2+1 < B) (j : ZMod h) :
    residue n h U B (pack B x * pack B y) j ↔
      cyc (centred n U x) (centred n U y) j = 0 := by
  rw [residue,recover x y a.1 b.1 big,correct x y a b,sub_eq_zero,
    ZMod.natCast_eq_natCast_iff]
  rfl

end BitRace.PowerClass.Shift.Packed

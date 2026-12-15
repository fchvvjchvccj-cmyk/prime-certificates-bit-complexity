import BitRace.Replay.EndCompact

/-! 由任意短区间内的见证恢复真实抛币字。缩放因子只要求可逆，允许合数。 -/

namespace BitRace.Frame.Factor.Half.SameWord
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Dispatch ShortOrder ShortOrder.Prefix.Reuse Marked.MontGuard
open PlusTrace.Solo.MarkedWord

variable {K M n p q r : ℕ} {z : Bits} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K}

variable {P : Focus.Pattern K 3} {hk : 3+3 ≤ K}
open StackSaving SquarePart.EndSign
variable {w s i X m : ℕ}


def word (w r i : ℕ) := 8*(8*(2^w+i)+r)+3
def slot (P : Focus.Pattern K 3) (n : ℕ) := prepend (P (digit K n)).val 0

theorem slot_lt (P : Focus.Pattern K 3) (n : ℕ) : slot P n < 8 := by
  have g := Focus.low_lt (P (digit K n)).val
  rw [(P _).property] at g
  exact g

theorem realize (P : Focus.Pattern K 3) (n : ℕ) (hi : i<2^w) :
    ∃ z : Bits, z.length=w+3 ∧ Focus.replace P n z=z ∧
      Marked.base z=word w (slot P n) i := by
  obtain ⟨l,eq,ll⟩ := StackSaving.repr (show 0<2^w+i by positivity)
  have sc : (2^w+i).size ≤ w+1 := Nat.size_le.mpr (by rw [pow_succ];omega)
  have lo : w < (2^w+i).size := Nat.lt_size.mpr (by omega)
  let a := P (digit K n)
  refine ⟨a.val++l,?_,?_,?_⟩
  · rw [List.length_append,a.property];omega
  · exact congrArg (a.val ++ ·) (List.drop_left' a.property)
  · rw [Marked.base,OrderSample.base,prepend_append,Octant.prepend_value a.val,
      a.property,← eq]
    unfold word slot
    rfl

theorem invert (ho : Odd n) (K : ℕ) : (Dispatch.scale K n).val.Coprime n := by
  have : NeZero n := ⟨by obtain ⟨t,ht⟩ := ho;omega⟩
  apply (ZMod.isUnit_iff_coprime _ _).mp
  rw [ZMod.natCast_zmod_val]
  have eq := ZMod.coe_mul_inv_eq_one _ (((Nat.coprime_two_left.mpr ho).pow_left K).pow_left
    (limbs n.size K))
  exact ⟨⟨_,_,(mul_comm _ _).trans eq,eq⟩,rfl⟩

theorem decode_eq (K n X : ℕ) (ho : Odd n) :
    decode n ((2^K)^limbs n.size K) X = X*(Dispatch.scale K n).val%n := by
  have : NeZero n := ⟨by obtain ⟨t,ht⟩ := ho;omega⟩
  rw [decode,ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod]
  rfl

theorem passes (ho : Odd n) (cp : X.Coprime n)
    (fail : (↑(X*(Dispatch.scale K n).val%n):ZMod n)^12≠1) :
    Frame.reject K n X = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have g := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (of_decide_eq_true h)
  rw [decode_eq _ _ _ ho,Nat.cast_mul,Nat.cast_pow] at g
  exact fail (((ZMod.isUnit_iff_coprime _ _).mpr cp).mul_left_inj.mp
    (g.trans (one_mul _).symm))

end BitRace.Frame.Factor.Half.SameWord

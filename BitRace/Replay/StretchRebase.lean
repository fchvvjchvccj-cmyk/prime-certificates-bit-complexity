import BitRace.Replay.StretchRunGcd

/-! Convert ordinary limbs directly to the signed layout. Only one
carry bit per lane is needed, and the side modulus is not recoded. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend
open Wheel
variable {K J : ℕ}

def unsigned (x : ℕ) (c : Bool) : ℤ := x+(c.toNat:ℤ)
def blockValue (d : Block K) (c : Bool) := unsigned d.val c
def carryBit (d : Block K) (c : Bool) :=
  decide (up (2^K) (blockValue d c) ≠ 0)

theorem limited (d : Block K) (c : Bool) :
    up (2^K) (blockValue d c) = ((carryBit d c).toNat:ℤ) := by
  have v : (d.val:ℤ)<(2:ℤ)^K := by exact_mod_cast d.isLt
  have b : (c.toNat:ℤ) ≤ 1 := by cases c <;> decide
  have hb : 0<(2:ℤ)^K := by positivity
  have lo : 0≤up (2^K) (blockValue d c) := by
    unfold up blockValue unsigned
    apply Int.ediv_nonneg <;> omega
  have hi : up (2^K) (blockValue d c) < 2 := by
    unfold up blockValue unsigned
    rw [Int.ediv_lt_iff_lt_mul hb]
    omega
  by_cases t : up (2^K) (blockValue d c)=0
  · simp [carryBit,t]
  · rw [carryBit,decide_eq_true t]
    change _=(1:ℤ)
    omega

theorem column_val (K x : ℕ) (c : Bool) :
    unsigned x c=blockValue (low K x) c + (2:ℤ)^K*(x/2^K:ℕ) := by
  have h : (x:ℤ)=((x%2^K:ℕ):ℤ)+(2:ℤ)^K*(x/2^K:ℕ) := by
    exact_mod_cast (Nat.mod_add_div x (2^K)).symm
  change (x:ℤ)+(c.toNat:ℤ) = ((x%2^K:ℕ):ℤ)+(c.toNat:ℤ)+_
  linarith

theorem stepUnsigned (K x : ℕ) (c : Bool) :
    bot (2^K) (unsigned x c) = bot (2^K) (blockValue (low K x) c) ∧
    up (2^K) (unsigned x c) = unsigned (x/2^K) (carryBit (low K x) c) := by
  rw [column_val K x c]
  constructor
  · exact low_congr ⟨_,by rw [add_sub_cancel_left]⟩
  · rw [drop_add (by positivity),limited,add_comm]
    rfl

end BitRace.PowerClass.Stretch.Sparse.Descend

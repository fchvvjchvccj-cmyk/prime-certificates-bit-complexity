import BitRace.Replay.GridScale

/-! 给统一三角抽样表选取乘积个数。取刚超过模数位长的一组，超出的位由商界吸收。 -/

namespace BitRace.ShortOrder.Triples
open Finset
open scoped Pointwise

variable {p b d H B Q w h r D k j t : ℕ} {A : Finset ℕ} {c : ZMod p}

open Focus.Sample

theorem side_bounds (hs : 18 ≤ h) : 1024 ≤ side h ∧ side h ≤ 4*h^2 := by
  unfold side amount
  constructor <;> nlinarith [Nat.mul_le_mul_right h hs]

def pieces (b : ℕ) := b/side b.size+1
def levels (b : ℕ) := (pieces b-1).size-1

theorem pieces_bound (hb : 131072 ≤ b) :
    side b.size ≤ 16*pieces b ∧ pieces b ≤ 2^(b.size-10) ∧
      b < side b.size*pieces b ∧ side b.size*pieces b ≤ b+side b.size := by
  have hs := (logarithm hb).1
  obtain ⟨lo,up⟩ := side_bounds hs
  have l := Nat.lt_mul_div_succ b (show 0 < side b.size by omega)
  have m := Nat.mul_div_le b (side b.size)
  have big : b < side b.size*pieces b := l
  have small : side b.size*pieces b ≤ b+side b.size := by
    rw [pieces,mul_add,mul_one]; omega
  refine ⟨?_,?_,big,small⟩
  · have f := fourth (show 17 ≤ b.size-1 by omega)
    rw [Nat.sub_add_cancel (by omega)] at f
    have g := f.trans (Nat.lt_size.mp (show b.size-1<b.size by omega))
    have sq : side b.size*side b.size ≤ 16*b := by
      calc
        _ ≤ (4*b.size^2)*(4*b.size^2) := Nat.mul_le_mul up up
        _ = 16*b.size^4 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ g
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<side b.size)
    nlinarith only [sq,big]
  · have bound : b/side b.size < 2^(b.size-10) := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<side b.size)).mpr
      apply (Nat.lt_size_self b).trans_le
      have eq : 2^b.size = 2^(b.size-10)*(1024:ℕ) := by
        rw [show (1024:ℕ)=(2:ℕ)^10 from rfl,← pow_add,Nat.sub_add_cancel (by omega)]
      rw [eq];exact Nat.mul_le_mul_left _ lo
    exact bound

theorem shape (hb : 131072 ≤ b) :
    2^levels b ≤ pieces b ∧ pieces b ≤ 2^(levels b+1) ∧
    depthSum (levels b) (pieces b) ≤ (b.size-10)*pieces b ∧ 18 ≤ pieces b := by
  obtain ⟨a,u,_,_⟩ := pieces_bound hb
  have g := (side_bounds (logarithm hb).1).1
  have pos := Nat.size_pos.mpr (show 0 < pieces b-1 by omega)
  have le := Nat.size_le.mpr (show pieces b-1 < 2^(b.size-10) by omega)
  have low : 2^levels b ≤ pieces b-1 := Nat.lt_size.mp (by unfold levels;omega)
  have hi : pieces b ≤ 2^(levels b+1) := by
    rw [levels,Nat.sub_add_cancel (by omega)]
    have := Nat.lt_size_self (pieces b-1)
    omega
  have u₁ := Nat.mul_le_mul_right (pieces b) (show levels b+1 ≤ b.size-10 by
    unfold levels;omega)
  have de := depthSum_spec (show 2^levels b ≤ pieces b by omega)
  refine ⟨by omega,hi,?_,by omega⟩
  nlinarith only [de,u₁,hi]

theorem grid_coupon (hb : 131072 ≤ b) :
    Coupon b (width 3 b) 5 (rootLimit b) (levels b) (pieces b) 2 (trim b.size)
      (twoLog b.size) := by
  have hs := (logarithm hb).1
  obtain ⟨lo,hi,sum,ge⟩ := shape hb
  obtain ⟨side_le,_,up,sm⟩ := pieces_bound hb
  have sa : (b-1).size ≤ b.size := Nat.size_le.mpr
    ((Nat.sub_le _ _).trans_lt (Nat.lt_size_self b))
  have tax : tariff b 5 ≤ b.size+7 := by unfold tariff;omega
  refine ⟨lo,hi,scale_log hs,?_,?_⟩
  · unfold trim
    omega
  have save := Nat.mul_le_mul_right (pieces b) (scale_slack hs)
  have t := Nat.mul_le_mul_left (trim b.size) sum
  have m := Nat.mul_le_mul_right (pieces b) tax
  have eq : side b.size*pieces b=width 3 b*pieces b+4*pieces b := by
    unfold side width; ring
  have ex : spill b (width 3 b) (pieces b)+b = side b.size*pieces b+1 := by
    change side b.size*pieces b+1-b+b=_
    exact Nat.sub_add_cancel (by omega)
  have cap : 3*rootLimit b ≤ 2*b+14 := by unfold rootLimit;omega
  nlinarith only [eq,ex,cap,m,t,save,ge,side_le,sm]

theorem grid_131072 :
    Coupon 131072 776 5 (rootLimit 131072) 7 168 2 31 11 ∧
    Coupon 131072 753 3 (rootLimit 131072) 7 173 2 30 11 := by
  constructor <;> constructor <;> decide +kernel

end BitRace.ShortOrder.Triples

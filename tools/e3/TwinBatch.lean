import Mathlib

namespace BitRace.Twin
/-- 二进 Jacobi 单步的精确符号。奇数减半差允许先计算负值再反号。 -/
def chi (y : ℕ) := ZMod.χ₈ (y : ZMod 8)

theorem dropTwo (x y : ℕ) (hy : Odd y) :
    jacobiSym (↑(2*x)) y = chi y * jacobiSym (↑x) y := by
  rw [Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.at_two hy,chi]

theorem subTwo (x y : ℕ) (hy : Odd y) :
    jacobiSym (↑(2*x+y)) y = chi y * jacobiSym (↑x) y := by
  rw [← dropTwo x y hy,Nat.cast_add,jacobiSym.mod_left,Int.add_emod_right,
    ← jacobiSym.mod_left]

theorem exchange (x y : ℕ) (hy : Odd y) :
    jacobiSym (↑y) (2*x+y) =
      (-1)^(y/2*((2*x+y)/2))*chi y*jacobiSym (↑x) y := by
  rw [jacobiSym.quadratic_reciprocity hy (Nat.odd_iff.mpr (by rw [Nat.odd_iff] at hy;omega)),
    subTwo x y hy,mul_assoc]

theorem nearNegative (x y : ℕ) (hy : Odd y) (e : 2*x ≤ y) :
    jacobiSym (↑(y-2*x)) y =
      jacobiSym (-1) y * chi y * jacobiSym (↑x) y := by
  rw [mul_assoc,← dropTwo x y hy,← jacobiSym.mul_left,neg_one_mul,Nat.cast_sub e,
      sub_eq_add_neg,add_comm,jacobiSym.mod_left,Int.add_emod_right,← jacobiSym.mod_left]

theorem third (x y : ℕ) : max (2*x+y) y ≤ 3*max x y := by omega

theorem ambiguous {x y u L : ℕ} (h : 2^(L+4)*u ≤ max x y)
    (d : x ≤ y+4*u) (r : y ≤ x+4*u) :
    2^L*((x-y+(y-x))/2*y) ≤ x*y := by
  have g : (x-y+(y-x))/2 ≤ 2*u := by omega
  rw [pow_add] at h
  have p := Nat.mul_le_mul_right u (show 1 ≤ 2^L by exact Nat.one_le_pow _ _ (by decide))
  rw [one_mul] at p
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  have t := Nat.mul_le_mul_left (2^L) g
  by_cases e : x ≤ y
  · rw [max_eq_right e] at h;linarith
  · rw [max_eq_left (by omega)] at h;linarith

theorem many {x y K N t : ℕ} (hx : x < (2^K)^N) (hy : y < (2^K)^N)
    (hk : 0 < K) (ht : (2^K)^t ≤ x*y) : t < 2*N := by
  have l := Nat.mul_lt_mul_of_lt_of_le hx hy.le (by positivity)
  rw [← pow_add,← two_mul] at l
  exact (Nat.pow_lt_pow_iff_right (by exact Nat.one_lt_pow hk.ne' (by decide))).mp (ht.trans_lt l)
end BitRace.Twin

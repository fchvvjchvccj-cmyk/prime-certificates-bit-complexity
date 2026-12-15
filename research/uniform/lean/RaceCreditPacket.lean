import RaceCreditLift

/-! 对已认证的不同素模数，只用位长和次高位计算保守下界。
    双计标志必须有局部同余证明，允许放弃双计。 -/
namespace BitRace.OrbitEnd.Credit

structure Packet where
  h : ℕ
  twice : Bool
  deriving DecidableEq, Repr

namespace Packet

def Valid (n d : ℕ) (a : Packet) :=
  a.h.Prime ∧ Eligible n d a.h ∧ (a.twice=true → n^d ≡ 1 [MOD a.h])

def unit (a : Packet) := if a.twice then a.h^2 else a.h
def bits (a : Packet) := a.h.size-1
def bonus (a : Packet) := a.twice && decide (3*2^a.bits≤2*a.h)
def points (a : Packet) := (if a.twice then 2*a.bits else a.bits)+a.bonus.toNat

variable {a b : Packet} {n d : ℕ}

theorem divides (ha : Valid n d a) (hn : 2≤n) : a.unit ∣ weight (n^d) a.h := by
  unfold unit weight
  split
  next ht =>
    have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow d n (by omega))).mp (ha.2.2 ht).symm
    rw [Nat.gcd_eq_left h,sq]
  · exact dvd_mul_right _ _

theorem separate (ha : Valid n d a) (hb : Valid n d b) (hne : a.h≠b.h) :
    a.unit.Coprime b.unit := by
  have hp := (Nat.coprime_primes ha.1 hb.1).mpr hne
  unfold unit
  split_ifs
  · exact (hp.pow_left _).pow_right _
  · exact hp.pow_left _
  · exact hp.pow_right _
  · exact hp

theorem lower (ha : 0<a.h) : 2^a.points ≤ a.unit := by
  have hl : 2^a.bits ≤ a.h :=
    Nat.lt_size.mp (by unfold bits;have := Nat.size_pos.mpr ha;omega)
  unfold points bonus unit
  cases ht : a.twice with
  | false => simpa using hl
  | true =>
    simp only [Bool.true_and,ite_true]
    rw [pow_add,pow_mul']
    by_cases h : 3*2^a.bits≤2*a.h
    · simp only [decide_eq_true h,Bool.toNat_true,pow_one]
      nlinarith only [Nat.pow_le_pow_left h 2,sq_nonneg (2^a.bits : ℤ)]
    · simpa [h] using Nat.pow_le_pow_left hl 2

theorem old (a : Packet) : (if a.twice then 2*a.bits else a.bits) ≤ a.points := by
  unfold points;omega

theorem topTwo (a : Packet) (ht : a.twice=true) (big : 1<a.h) :
    a.bonus=true ↔ 2^(a.bits-1)≤a.h-2^a.bits := by
  have hb : 0<a.bits := by unfold bits;have := Nat.lt_size.mpr (show 2^1≤a.h by omega);omega
  have he : 2^a.bits=2^(a.bits-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel hb]
  simp only [bonus,ht,Bool.true_and,decide_eq_true_eq]
  have : 0<(2:ℕ)^(a.bits-1) := by positivity
  omega

end Packet
end BitRace.OrbitEnd.Credit

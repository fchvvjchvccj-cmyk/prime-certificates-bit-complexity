import BitRace.Replay.StretchDescentCost

/-! The gcd step accepts no composite and claims no primality.
A nonzero terminal residue that has any common factor with the
modulus is a valid rejection. Scaling introduces no spurious hit. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend
open Finset

variable {K J n y h : ℕ}

def residue (K J n y h : ℕ) [NeZero n] :=
  (Mont.pair (Atlas.scale K J n) (y : ZMod n) h).2.val

theorem genuine [NeZero n] (oddn : Odd n) (K J y h : ℕ) :
    Nat.gcd n (residue K J n y h) = Nat.gcd n (Seek.total y h) := by
  have e : (Mont.pair (Atlas.scale K J n) (y : ZMod n) h).2 =
      ((((2^K)^J * Seek.total y h : ℕ) : ZMod n)) := by
    simp only [Mont.pair,Atlas.scale,Nat.cast_mul,Seek.total,Nat.cast_sum,Nat.cast_pow]
  rw [residue,e,ZMod.val_natCast,Nat.gcd_comm,← Nat.gcd_rec]
  have cp : Nat.Coprime n ((2^K)^J) := ((Nat.coprime_two_right.mpr oddn).pow_right _).pow_right _
  exact Nat.gcd_mul_right_right_of_gcd_eq_one cp

def partialHit (K J n y h : ℕ) [NeZero n] :=
  decide (0<residue K J n y h ∧ 1<Nat.gcd n (residue K J n y h))

theorem splits [NeZero n] (oddn : Odd n) (K J y h : ℕ) :
    partialHit K J n y h=true ↔ 1<Nat.gcd n (Seek.total y h) ∧
      Nat.gcd n (Seek.total y h)<n := by
  rw [partialHit,decide_eq_true_eq,← genuine oddn K J y h]
  let u := residue K J n y h
  have lt : u<n := ZMod.val_lt _
  constructor
  · rintro ⟨p,g⟩
    exact ⟨g,lt_of_le_of_lt (Nat.gcd_le_right n p) lt⟩
  · rintro ⟨g,p⟩
    refine ⟨Nat.pos_of_ne_zero ?_,g⟩
    intro z
    rw [z,Nat.gcd_zero_right] at p
    exact (Nat.lt_irrefl _) p

theorem negative [NeZero n] (oddn : Odd n) (hit : partialHit K J n y h=true) :
    ¬n.Prime := by
  obtain ⟨low,high⟩ := (splits oddn K J y h).mp hit
  intro p
  have d := (Nat.dvd_prime p).mp (Nat.gcd_dvd_left n (Seek.total y h))
  omega

end BitRace.PowerClass.Stretch.Sparse.Descend

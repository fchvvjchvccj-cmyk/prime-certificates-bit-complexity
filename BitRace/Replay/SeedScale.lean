import BitRace.OffsetRace

/-! Explicit short-seed parameters. The small integer cutoff has
about two sevenths of the input bits, up to a logarithmic correction. -/
namespace BitRace.ShortSeeds

def digits (b : ℕ) := (2*(b+2*b.size+3))/7 + 1
def levels (b : ℕ) := b+2*b.size-3*digits b
def slack (b : ℕ) := 2^b.size
def horizon (b : ℕ) := 2^levels b
def limit (b : ℕ) := 2^digits b

variable {b n : ℕ}

theorem digits_bounds (hb : 2048 ≤ b) :
    2*(b+2*b.size+3) < 7*digits b ∧ 7*digits b ≤ 2*b+4*b.size+13 ∧
    2*b.size < digits b ∧ 3*digits b ≤ b+2*b.size ∧
    3*digits b < b ∧ digits b < b-1 := by
  have := AffineBox.log_small _ hb
  unfold digits
  omega

theorem seed_size (hb : 2048 ≤ n.size) : 2 ≤ limit n.size ∧ limit n.size < n := by
  obtain ⟨_,_,lo,_,_,hi⟩ := digits_bounds hb
  unfold limit
  exact ⟨(show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.pow_lt_pow_right (by decide) hi).trans_le (Nat.lt_size.mp (by omega))⟩

theorem margin (hb : 2048 ≤ b) : slack b ^ 2 < limit b := by
  rw [slack,limit,← pow_mul,mul_comm b.size]
  exact Nat.pow_lt_pow_right (by decide) (digits_bounds hb).2.2.1

theorem space (hb : 2048 ≤ n.size) : slack n.size^2*n < limit n.size^3*horizon n.size := by
  have hi := (digits_bounds hb).2.2.2.1
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self n) (by unfold slack;positivity))
  rw [slack,limit,horizon,← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold levels;omega)

theorem reach (hb : 2048 ≤ b) :
    (3*(horizon b+1))^(2*slack b) ≤ limit b^(slack b-1) := by
  obtain ⟨strict,_,_,hi,_,lt⟩ := digits_bounds hb
  have gt : b < slack b := Nat.lt_size_self b
  have exp : (levels b+3)*(2*slack b) ≤ digits b*(slack b-1) := by
    have mk : (levels b+3)*2 + 1 ≤ digits b := by unfold levels;omega
    have wide := Nat.mul_le_mul_right (slack b) mk
    rw [Nat.mul_sub,mul_one,← mul_assoc]
    rw [add_mul,one_mul] at wide
    omega
  have high : 3*(horizon b+1) ≤ 2^(levels b+3) := by
    rw [horizon,pow_add]
    have : 0 < 2^levels b := by positivity
    omega
  refine (Nat.pow_le_pow_left high (2*slack b)).trans ?_
  rw [limit,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) exp

end BitRace.ShortSeeds

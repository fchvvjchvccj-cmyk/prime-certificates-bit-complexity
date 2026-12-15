import Init

/-!
# Probe: signed correction for noncanonical Montgomery rows

An arithmetic contract, not a proof of the byte circuit, of its time, or
of a primality criterion.  A product row supplies its actual cancellation
digit q and the divisibility proof.  In particular z need not be canonical.
No primality, coprimality or faithfulness of unverified input is assumed.
-/

namespace BitRace.Replay.ProbeBounds

/-- The same half-open interval applies to the preserved base and both
adjacent residues. -/
def Row (n a : Int) : Prop := 0 ≤ a ∧ a < 3 * n

def mixed (a b z : Int) : Int := 2 * a + 2 * b - z

/-- Exact signed comparison in one trial. The maximum eligible candidate is
the floor, including when the register contains a negative correction. -/
theorem trial {n : Int} (hn : 0 < n) (u k : Int) :
    k * n ≤ u ↔ k ≤ u / n :=
  (Int.le_ediv_iff_mul_le hn).symm

theorem mixed_grid {n a b z : Int} (hn : 0 < n)
    (ha : Row n a) (hb : Row n b) (hz : Row n z) :
    (-3) * n < mixed a b z ∧ mixed a b z < 12 * n ∧
    -3 ≤ mixed a b z / n ∧ mixed a b z / n ≤ 11 := by
  unfold Row at ha hb hz
  unfold mixed
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact Int.le_ediv_of_mul_le hn (by omega)
  · have h := Int.ediv_lt_of_lt_mul (b := 12) (a := 2 * a + 2 * b - z) hn (by omega)
    omega

theorem square_grid {n a : Int} (hn : 0 < n) (ha : Row n a) :
    0 ≤ 4 * a / n ∧ 4 * a / n ≤ 11 := by
  unfold Row at ha
  refine ⟨Int.ediv_nonneg (by omega) (by omega), ?_⟩
  have h := Int.ediv_lt_of_lt_mul (b := 12) (a := 4 * a) hn (by omega)
  omega

/-- If a finite selector uses the largest successful comparison, then the
actual subtraction yields the canonical residue, with no unsigned truncation. -/
theorem selected {n : Int} (hn : 0 < n) (u k : Int)
    (lo : k * n ≤ u) (hi : u < (k + 1) * n) :
    k = u / n ∧ u - k * n = u % n ∧
    0 ≤ u - k * n ∧ u - k * n < n := by
  have a := (trial hn u k).mp lo
  have b := Int.ediv_lt_of_lt_mul hn hi
  have h : k = u / n := by omega
  have e := Int.ediv_mul_add_emod u n
  rw [← h] at e
  have hm := Int.emod_nonneg u (show n ≠ 0 by omega)
  have hu := Int.emod_lt_of_pos u hn
  exact ⟨h, by omega, by omega, by omega⟩

theorem product {n a b : Int} (hn : 0 < n) (ha : Row n a) (hb : Row n b) :
    0 ≤ a * b ∧ a * b < 9 * (n * n) := by
  have lo := Int.mul_nonneg ha.1 hb.1
  have s := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt ha.2) hb.1
  have t := Int.mul_lt_mul_of_pos_left hb.2 hn
  rw [Int.mul_assoc 3 n b] at s
  rw [Int.mul_comm n (3 * n), Int.mul_assoc 3 n n] at t
  exact ⟨lo, by omega⟩

def red (n r a b q : Int) : Int := (a * b + q * n) / r

/-- The size bound even holds for the floor without any cancellation
assumption. That assumption is needed for the congruence below. -/
theorem red_bound {n r a b q : Int} (hn : 0 < n) (hr : 16 * n ≤ r)
    (ha : Row n a) (hb : Row n b) (hq : 0 ≤ q ∧ q < r) :
    0 ≤ red n r a b q ∧ 16 * red n r a b q < 25 * n := by
  have h0 : 0 < r := by omega
  have hab := product hn ha hb
  have hqn := Int.mul_nonneg hq.1 (Int.le_of_lt hn)
  have hq' := Int.mul_lt_mul_of_pos_right hq.2 hn
  have hnr := Int.mul_le_mul_of_nonneg_right hr (Int.le_of_lt hn)
  rw [Int.mul_comm r n] at hq'
  rw [Int.mul_assoc 16 n n, Int.mul_comm r n] at hnr
  have hu := Int.ediv_mul_le (a * b + q * n) (show r ≠ 0 by omega)
  unfold red
  refine ⟨Int.ediv_nonneg (by omega) (Int.le_of_lt h0), ?_⟩
  refine Int.lt_of_mul_lt_mul_right (a := r) ?_ (Int.le_of_lt h0)
  rw [Int.mul_assoc 16 _ r, Int.mul_assoc 25 n r]
  omega

/-- A checked digit and its signed linear part define a closed interface
for the next row. The congruence is left scaled; no unjustified cancellation
in a composite ring is performed. -/
theorem next_row {n r a b q : Int} (hn : 0 < n) (hr : 16 * n ≤ r)
    (ha : Row n a) (hb : Row n b) (hq : 0 ≤ q ∧ q < r)
    (exactDigit : r ∣ a * b + q * n) (u k : Int)
    (lo : k * n ≤ u) (hi : u < (k + 1) * n) :
    Row n (red n r a b q + (u - k * n)) ∧
      ((red n r a b q + (u - k * n)) * r) % n = (a * b + u * r) % n := by
  have h := red_bound hn hr ha hb hq
  obtain ⟨_, he, hl, hu⟩ := selected hn u k lo hi
  constructor
  · unfold Row
    omega
  · unfold red
    rw [he, Int.add_mul, Int.ediv_mul_cancel_of_dvd exactDigit,
      Int.add_right_comm (a * b) (q * n), Int.add_mul_emod_self_right]
    apply Int.add_emod_eq_add_emod_left
    rw [Int.mul_emod (u % n) r n, Int.mul_emod u r n, Int.emod_emod]

/-- The last mixed byte carries at most seven in the positive direction,
including the wider signed candidate grid. -/
theorem mixed_byte {h a b z m k c : Int}
    (hh : 0 ≤ h ∧ h ≤ 255) (ha : 0 ≤ a ∧ a ≤ 255)
    (hb : 0 ≤ b ∧ b ≤ 255) (hz : 0 ≤ z ∧ z ≤ 255)
    (hm : 0 ≤ m ∧ m ≤ 255) (hk : -3 ≤ k ∧ k ≤ 11)
    (hc : -12 ≤ c ∧ c ≤ 7) :
    -12 ≤ (h + mixed a b z - k * m + c) / 256 ∧
    (h + mixed a b z - k * m + c) / 256 ≤ 7 := by
  have lo := Int.mul_le_mul_of_nonneg_right hk.1 hm.1
  have hi := Int.mul_le_mul_of_nonneg_right hk.2 hm.1
  unfold mixed
  omega

theorem square_byte {h a m k c : Int}
    (hh : 0 ≤ h ∧ h ≤ 255) (ha : 0 ≤ a ∧ a ≤ 255)
    (hm : 0 ≤ m ∧ m ≤ 255) (hk : 0 ≤ k ∧ k ≤ 11)
    (hc : -11 ≤ c ∧ c ≤ 4) :
    -11 ≤ (h + 4 * a - k * m + c) / 256 ∧
    (h + 4 * a - k * m + c) / 256 ≤ 4 := by
  have lo := Int.mul_nonneg hk.1 hm.1
  have hi := Int.mul_le_mul_of_nonneg_right hk.2 hm.1
  omega

/-- Unrestricted interval endpoints really require the extreme table slots.
This is an interval fact, not a claim of reachability in a machine trace. -/
theorem extreme_slots {n : Int} (hn : 4 ≤ n) :
    mixed 0 0 (3 * n - 1) / n = -3 ∧
    mixed (3 * n - 1) (3 * n - 1) 0 / n = 11 := by
  have hp : 0 < n := by omega
  unfold mixed
  constructor <;> apply (Int.ediv_eq_iff_of_pos hp).mpr <;> omega

end BitRace.Replay.ProbeBounds

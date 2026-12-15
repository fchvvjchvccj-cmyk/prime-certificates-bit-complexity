import BitRace.Replay.StretchFilter
import BitRace.Replay.StretchRecognize

/-! A one-pass factor-pair sensor. The low-block lookup table selects a
symmetric pair of offsets bounded by 151. No square root of the complete
input is needed, only one function on a fixed finite alphabet. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Pair

variable {K J n : ℕ}

def skew (z : ℕ) := min 75 (Nat.sqrt (5776-z))
def lo (z : ℕ) := 76-skew z
def hi (z : ℕ) := 76+skew z

theorem small (z : ℕ) : 1 ≤ lo z ∧ lo z ≤ 151 ∧ 1 ≤ hi z ∧ hi z ≤ 151 := by
  have bound : skew z ≤ 75 := min_le_left _ _
  unfold lo hi
  omega

def spike (v : ℕ) : Vector := fun i => if i=0 then v else 0

theorem spike_le (v : ℕ) (i : Slot) : spike v i ≤ v := by
  unfold spike
  split <;> omega

theorem spike_cyclic (v w : ℕ) (i : Slot) :
    cyclic (spike v) (spike w) i = spike (v*w) i := by
  rw [cyclic,Finset.sum_eq_single 0]
  · simp only [spike,ite_true,sub_zero]
    split <;> simp
  · intro k _ ne
    exact mul_eq_zero_of_left (ite_eq_right ne) _
  · simp

theorem spike_criterion (v w n : ℕ) (j : Slot) :
    vote n (spike v) (spike w) j = true ↔ n ∣ v*w := by
  rw [vote,decide_eq_true_eq]
  simp only [spike_cyclic]
  constructor
  · intro ok
    have eq := (ok 0).trans (ok 1).symm
    rw [spike,spike,ite_eq_left rfl,ite_eq_right (by decide),Nat.zero_mod] at eq
    exact Nat.dvd_of_mod_eq_zero eq
  · intro dvd i
    have vanish (k : Slot) : spike (v*w) k % n = 0 := by
      unfold spike
      split
      · exact Nat.mod_eq_zero_of_dvd dvd
      · exact Nat.zero_mod _
    rw [vanish,vanish]

def first (K J n : ℕ) := lo (n%2^K) + extract K J n
def second (K J n : ℕ) := hi (n%2^K) + extract K J n

theorem interior (radix : 152 < 2^K) (live : 0 < extract K J n) :
    1 < first K J n ∧ first K J n < n ∧ 1 < second K J n ∧ second K J n < n := by
  have D : 2^K ≤ extract K J n := by
    have ht : 1 ≤ marked K (J-1) (n/2^K) := by
      by_contra! bad
      rw [extract,show marked K (J-1) (n/2^K) = 0 by omega,Nat.mul_zero] at live
      omega
    exact (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ ht)
  obtain ⟨l,h,l',h'⟩ := small (n%2^K)
  have L := extract_bound K J n
  unfold first second
  omega

theorem reject (radix : 152 < 2^K) (live : 0 < extract K J n)
    (dvd : n ∣ first K J n * second K J n) : ¬ n.Prime := by
  intro prime
  obtain ⟨a,b,c,d⟩ := interior radix live
  rcases prime.dvd_mul.mp dvd with hit | hit
  · exact (not_le_of_gt b) (Nat.le_of_dvd (by omega) hit)
  · exact (not_le_of_gt d) (Nat.le_of_dvd (by omega) hit)

end BitRace.PowerClass.Stretch.Nineteen.Pair

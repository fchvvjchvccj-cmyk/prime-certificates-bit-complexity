import BitRace.Replay.Pair
import BitRace.Replay.Gap
import BitRace.EF.Generator

/-! Retry accounting. No independence of the cost and the success flag is assumed. -/
namespace BitRace.Replay.Tree

def bad (t : Tree) := t.leaves.filter (fun z => ¬ t.accept z = true)
def mass (t : Tree) := t.good.sum weight
def failed (t : Tree) := t.bad.sum (fun z => weight z * (t.cost z : ℚ))

def Pays (t : Tree) (b : ℕ) : Prop :=
  t.leaves.sum (fun z => weight z * (t.cost z : ℚ)) < (CM.U b : ℚ) * t.mass

/-- The unused budget of successful leaves must pay for every failed attempt.
The subtraction is signed. An expensive successful leaf contributes a deficit. -/
theorem pays_iff (t : Tree) (b : ℕ) :
    t.Pays b ↔ t.failed < t.good.sum (fun z => weight z * ((CM.U b : ℚ) - t.cost z)) := by
  let f := fun z => weight z * (t.cost z : ℚ)
  have total : t.good.sum f + t.bad.sum f = t.leaves.sum f :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have margin : t.good.sum (fun z => weight z * ((CM.U b : ℚ) - t.cost z)) =
      t.mass * CM.U b - t.good.sum f := by
    simp only [mass, f, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  change t.leaves.sum f < (CM.U b : ℚ) * t.mass ↔ t.bad.sum f < _
  rw [margin, ← total, mul_comm (CM.U b : ℚ)]
  constructor <;> intro h <;> linarith

/-- Exact replay criterion with the verifier's unused steps and the one-step
end check accounted for separately from the cost of writing successful words. -/
theorem gap_iff (t : Tree) (b : ℕ) :
    t.Pays b ↔
      t.failed + t.good.sum (fun z => weight z * (z.length : ℚ)) <
        ((CM.gap b : ℚ) + 1) * t.mass +
        t.good.sum (fun z => weight z * ((CM.V b : ℚ) - (t.time z + 1 : ℚ))) := by
  rw [pays_iff, ← lt_sub_iff_add_lt]
  unfold mass
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply iff_of_eq
  apply congrArg (fun x : ℚ => t.failed < x)
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [CM.U_eq_V_add_gap, cost]
  push_cast
  ring

theorem bad_mass (t : Tree) : t.bad.sum weight = 1 - t.mass := by
  have h : t.good.sum weight + t.bad.sum weight = t.leaves.sum weight :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [mass, ← t.mass_one]
  linarith

/-- A convenient sufficient rule for a core with cheap negative outcomes.
The two bounds are per attempt. The probability may depend on the input. -/
theorem pays_of_bounds {t : Tree} {b : ℕ} {s f : ℚ}
    (goodCost : ∀ z ∈ t.good, (t.cost z : ℚ) ≤ s)
    (badCost : ∀ z ∈ t.bad, (t.cost z : ℚ) ≤ f)
    (strict : (1 - t.mass) * f < t.mass * ((CM.U b : ℚ) - s)) :
    t.Pays b := by
  rw [pays_iff]
  calc
    t.failed ≤ (1 - t.mass) * f := by
      rw [← bad_mass, Finset.sum_mul]
      exact Finset.sum_le_sum fun z hz =>
        mul_le_mul_of_nonneg_left (badCost z hz) (EF.weight_pos z).le
    _ < _ := strict
    _ ≤ _ := by
      rw [mass, Finset.sum_mul]
      exact Finset.sum_le_sum fun z hz =>
        mul_le_mul_of_nonneg_left (sub_le_sub_left (goodCost z hz) _) (EF.weight_pos z).le

/-- With at least half the mass successful, the sum of the two maximum
generator times needs to beat U. -/
theorem pays_of_half {t : Tree} {b s f : ℕ} (half : (1 : ℚ) / 2 ≤ t.mass)
    (goodCost : ∀ z ∈ t.good, t.cost z ≤ s) (badCost : ∀ z ∈ t.bad, t.cost z ≤ f)
    (strict : s + f < CM.U b) : t.Pays b := by
  apply pays_of_bounds (s := (s : ℚ)) (f := (f : ℚ))
    (fun z hz => Nat.cast_le.mpr (goodCost z hz)) (fun z hz => Nat.cast_le.mpr (badCost z hz))
  have h : (s : ℚ) + f < CM.U b := by exact_mod_cast strict
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (show 1 - t.mass ≤ t.mass by linarith) (Nat.cast_nonneg f))
    (mul_lt_mul_of_pos_left (by linarith) (by linarith))

/-- Link to E. If a good verification takes at most V−1, the same good
generation takes at most V−2+length. Equality at gap+1 is safe. -/
theorem pays_of_gap {t : Tree} {b L F : ℕ} (half : (1 : ℚ) / 2 ≤ t.mass)
    (verify : ∀ z ∈ t.good, t.time z + 1 < CM.V b)
    (length : ∀ z ∈ t.good, z.length ≤ L)
    (failure : ∀ z ∈ t.bad, t.cost z ≤ F)
    (room : L + F ≤ CM.gap b + 1) (hb : 65 ≤ b) : t.Pays b := by
  have hV : 2 ≤ CM.V b := by
    have := CM.V_mono hb
    have small : CM.V 65 = 2145 := by
      rw [CM.V_step (by decide : 64 < 65), CM.V_small (by decide : CM.q 65 ≤ 64)]
      norm_num [CM.q]
    omega
  apply pays_of_half (s := CM.V b - 2 + L) half _ failure
  · have := CM.U_eq_V_add_gap b
    omega
  · intro z hz
    have := verify z hz
    have := length z hz
    unfold cost
    omega

/-- Constant generator costs at mass 1/2 give the sharp 2048-bit boundary. -/
theorem retry_2048 (f : ℕ) :
    (1 / 2 : ℚ) * 2804027 + (1 / 2 : ℚ) * f < (CM.U 2048 : ℚ) * (1 / 2) ↔ f ≤ 4046 := by
  rw [CM.costs_2048.1]
  norm_num
  constructor
  · intro h
    have hf : (f : ℚ) < 4047 := by linarith
    have : f < 4047 := by exact_mod_cast hf
    omega
  · intro h
    have : (f : ℚ) ≤ 4046 := by exact_mod_cast h
    linarith

end BitRace.Replay.Tree

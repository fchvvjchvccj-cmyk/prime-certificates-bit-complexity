import tools.e3.IntervalCount

/-! 每加入一个素数，递推到同一原区间的两种整除条件。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}

def clean (S : Finset ℕ) (d : ℕ) : Prop := ∀ q ∈ S, q.Coprime d
def err (y L : ℕ) (S : Finset ℕ) (d : ℕ) : ℝ := |total y L S d - L*density S|

theorem err_insert (fresh : q ∉ S) (hd : q.Coprime d) :
    err y L (insert q S) d ≤ err y L S d + err y L S (q*d) / (q:ℝ) := by
  unfold err density
  rw [split hd,prod_insert fresh]
  generalize (∏ i ∈ S, (1-1/(i:ℝ))) = a
  rw [show total y L S d - total y L S (q*d)/q - L*((1-1/(q:ℝ))*a) =
    (total y L S d - L*a) - (total y L S (q*d) - L*a)/q by ring]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)]

theorem split_bound {a b c v r : ℝ} (rv : 0 ≤ r) (step : c ≤ a+b/r)
    (ha : 2^(t+1)*a ≤ v) (hb : 2^t*b ≤ v) :
    2^(t+1)*c ≤ (1+2/r)*v := by
  calc
    _ ≤ 2^(t+1)*(a+b/r) := mul_le_mul_of_nonneg_left step (by positivity)
    _ = 2^(t+1)*a + 2/r*(2^t*b) := by rw [pow_succ];ring
    _ ≤ v+2/r*v := add_le_add ha (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

theorem loose (h : ∀ q ∈ S, Nat.Prime q) (k : ∀ q ∈ T, Nat.Prime q)
    (dis : Disjoint S T) (small : err y L S d ≤ L*density S) :
    err y L (S ∪ T) d ≤ 2*loss T*(L*density S) := by
  have m : (0:ℝ) ≤ L*density S := mul_nonneg (by positivity) (density_pos h).le
  have up := (abs_sub_le_iff.mp small).1
  have le : (L:ℝ)*density (S ∪ T) ≤ L*density S := by
    rw [density,prod_union dis,← mul_assoc]
    exact mul_le_of_le_one_right m (density_le k)
  have low : (0:ℝ) ≤ L*density (S ∪ T) := by
    rw [density,prod_union dis,← mul_assoc]
    exact mul_nonneg m (density_pos k).le
  have high := total_le (y:=y) (L:=L) (d:=d) (subset_union_left (s₁:=S) (s₂:=T))
  have z := total_nonneg (y:=y) (L:=L) (S:=S ∪ T) (d:=d)
  have extra := mul_le_mul_of_nonneg_right (loss_ge (S:=T)) m
  unfold err
  rw [abs_sub_le_iff]
  constructor <;> linarith

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval

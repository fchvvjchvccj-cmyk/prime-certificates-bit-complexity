import BitRace.OctantRace
import BitRace.Replay.FrameTight

/-! 真正的制证平均费用。只给选中的成功叶定较短上限。
    所有选中后失败的叶可用完整核验余量，前筛和七类未选字也各自收费。 -/

namespace BitRace.Octant.Delayed
open Replay Finset
variable {b H s k : ℕ} {t : Tree} {A : Finset Bits}


def win (t : Tree) (A : Finset Bits) := A.filter fun z => t.accept z = true

theorem price (sub : A ⊆ t.leaves) (portion : 8*A.sum weight=1)
    (hit : ∀ z ∈ A, t.accept z = true → t.cost z ≤ H+8+s)
    (miss : ∀ z ∈ A, t.accept z ≠ true → t.cost z ≤ CM.U b)
    (skip : ∀ z ∈ t.leaves, z ∉ A → t.cost z ≤ H+4) :
    let y := (lost t A).sum weight
    ∑ z ∈ t.leaves, weight z * t.cost z ≤
      7/8*((H:ℚ)+4)+(1/8-y)*(H+8+s:ℚ)+y*CM.U b := by
  let F (z : Bits) := weight z * (t.cost z : ℚ)
  have bound (D : Finset Bits) (c : ℕ) (h : ∀ z ∈ D, t.cost z ≤ c) :
      D.sum F ≤ D.sum weight * c := by
    rw [sum_mul]
    exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      (by exact_mod_cast h z hz) (EF.weight_pos z).le
  have out : (t.leaves \ A).sum F ≤ ((t.leaves \ A).sum weight)*((H:ℚ)+4) := by
    have aux := bound (t.leaves \ A) (H+4) (fun z h => skip z (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)
    push_cast at aux
    exact aux
  have ok : (win t A).sum F ≤ (win t A).sum weight * ((H:ℚ)+8+s) := by
    have aux := bound (win t A) (H+8+s) (fun z h => hit z (mem_filter.mp h).1 (mem_filter.mp h).2)
    push_cast at aux
    exact aux
  have bad := bound (lost t A) (CM.U b) (fun z h => miss z (mem_filter.mp h).1 (mem_filter.mp h).2)
  have whole : (t.leaves \ A).sum weight + A.sum weight = 1 := (sum_sdiff sub).trans t.mass_one
  have add (g : Bits → ℚ) : (win t A).sum g + (lost t A).sum g = A.sum g :=
    sum_filter_add_sum_filter_not _ _ _
  rw [show (t.leaves \ A).sum weight=7/8 by linarith only [whole,portion]] at out
  rw [show (win t A).sum weight=1/8-(lost t A).sum weight by
    linarith only [add weight,portion]] at ok
  change t.leaves.sum F ≤ _
  rw [← sum_sdiff sub,← add F,← add_assoc]
  exact add_le_add (add_le_add out ok) bad

theorem balance {y h u m a d : ℚ}
    (mass : 1/8-y ≤ m) (risk : d*y<1) (pos : 0<d)
    (cost : d*(7*(h+4)+(h+8+a))+16*u ≤ d*u+8*(h+8+a))
    (spread : h+8+a < 2*u) (hu : 0≤u) :
    7/8*(h+4)+(1/8-y)*(h+8+a)+y*u < u*m := by
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left mass hu)
  have debt := mul_lt_mul_of_pos_right risk (sub_pos.mpr spread)
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith only [debt,cost]

def Window (b H k s : ℕ) :=
  0<k ∧ H+8+s < 2*CM.U b ∧
    k*(7*(H+4)+(H+8+s))+16*CM.U b ≤ k*CM.U b+8*(H+8+s)

theorem pays (sub : A ⊆ t.leaves) (portion : 8*A.sum weight=1)
    (risk : (k:ℚ)*(lost t A).sum weight < 1)
    (hit : ∀ z ∈ A, t.accept z = true → t.cost z ≤ H+8+s)
    (miss : ∀ z ∈ A, t.accept z ≠ true → t.cost z ≤ CM.U b)
    (skip : ∀ z ∈ t.leaves, z ∉ A → t.cost z ≤ H+4)
    (room : Window b H k s) : t.Pays b := by
  have low := leakage sub
  have mass : 1/8-(lost t A).sum weight ≤ t.mass := by linarith only [low,portion]
  apply lt_of_le_of_lt (price sub portion hit miss skip)
  exact balance mass risk (by exact_mod_cast room.1) (by exact_mod_cast room.2.2)
    (by exact_mod_cast room.2.1) (by positivity)

end BitRace.Octant.Delayed

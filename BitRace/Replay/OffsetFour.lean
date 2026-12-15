import BitRace.Replay.OffsetLine

namespace BitRace.Offset
open Finset
variable {n H : ℕ} {g : ZMod n}

def Four.Holds (g : ZMod n) (w : Four) :=
  (g+w.a)*(g+w.b) = (g+w.c)*(g+w.e)

theorem cancel (g : ZMod n) (w : Four) :
    w.Holds g ↔ g*w.slope+(w.constant : ZMod n) = 0 := by
  unfold Four.Holds Four.slope Four.constant
  rw [← sub_eq_zero]
  push_cast
  ring_nf

theorem four {d r : ℤ} (pos : 0 < d) (le : d ≤ H) (lo : -(H:ℤ)^2 ≤ r) (hi : r ≤ (H:ℤ)^2) :
    ∃ w : Four, w.Small H ∧ w.Distinct ∧ w.slope = d ∧ w.constant = r := by
  let L := line pos le lo hi
  obtain ⟨j,a,b,h⟩ := L.choose
  exact ⟨L.row j,L.small a b,h,L.parameters j⟩

theorem of_drift (h : Drift g H) :
    ∃ w : Four, w.Small H ∧ w.Distinct ∧ 0 < w.slope ∧ w.Holds g := by
  obtain ⟨d,pos,le,r,lo,hi,eq⟩ := h
  have pos' : 0 < (d:ℤ) := by exact_mod_cast pos
  obtain ⟨w,small,dist,s,c⟩ := four pos' (by exact_mod_cast le : (d:ℤ) ≤ (H:ℤ)) lo hi
  exact ⟨w,small,dist,by omega,(cancel g w).mpr (by rw [s,c,Int.cast_natCast];exact eq)⟩

theorem identity (w : Four) (y : ℤ) :
    (y+w.a)*(y+w.b)-(y+w.c)*(y+w.e) = y*w.slope+w.constant := by
  unfold Four.slope Four.constant
  ring

/-- Applying the same scaling factor to all four labels leaves the
identity valid. No division is used by the product check. -/
theorem scaled (w : Four) (g t : ZMod n) (h : w.Holds g) :
    ((g+w.a)*t)*((g+w.b)*t) = ((g+w.c)*t)*((g+w.e)*t) := by
  rw [mul_mul_mul_comm,show (g+w.a)*(g+w.b) = (g+w.c)*(g+w.e) from h]
  ring

end BitRace.Offset

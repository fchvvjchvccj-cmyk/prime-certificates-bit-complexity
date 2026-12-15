import RaceRatioMore

/-! 固定比例的等赋值分支，以及两种同宽见证在共同费用之外的差。 -/
namespace BitRace.Ratio
variable {u v d C : ℕ}

theorem equalRoot (eq : C=(1+u*d)*(1+v*d)) :
    Nat.sqrt (4*u*v*C+(u-v)^2+(v-u)^2)=2*u*v*d+u+v := by
  have t : (u-v)^2+(v-u)^2+2*u*v=u^2+v^2 := by
    rcases le_total u v with h|h
    · rw [Nat.sub_eq_zero_of_le h]
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      ring
    · rw [Nat.sub_eq_zero_of_le h]
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      ring
  have e : 4*u*v*C+(u-v)^2+(v-u)^2=(2*u*v*d+u+v)^2 := by
    rw [eq]
    nlinarith only [t]
  rw [e,sq]
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    exact Nat.sqrt_lt.mpr (Nat.mul_self_lt_mul_self (Nat.lt_succ_self _))
  · exact Nat.le_sqrt.mpr le_rfl

theorem shortInputs (p q : ℕ) (hq : 1<q) :
    (2*p*q+1-1-2*p)*2 ≥ (2*p*q+1-1) := by
  have t := Nat.mul_le_mul_left (2*p) (show 2≤q by omega)
  omega

def trips (s m g l : ℕ) := 2+s*(g+3)+m*(l+2)
def back (g : ℕ) := 128*g+2

theorem discount (s m g l : ℕ) (fit : l≤g) :
    trips s m g g * back g = trips s m g l * back g + m*(g-l)*back g := by
  unfold trips
  rw [← Nat.add_mul]
  congr 1
  conv => lhs; rhs; rhs; rw [show g+2=l+2+(g-l) by omega]
  ring

theorem cubic (s m g : ℕ) :
    128*s*g*g ≤ trips s m g g * back g := by
  calc
    _ = s*g*(128*g) := by ring
    _ ≤ _ := Nat.mul_le_mul (by unfold trips;rw [Nat.mul_add s];omega)
      (by unfold back;omega)

end BitRace.Ratio

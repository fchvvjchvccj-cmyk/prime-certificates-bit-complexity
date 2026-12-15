import BitRace.Replay.StretchPairRun
import BitRace.Replay.StretchWitness

/-! An infinite family of products with 76 possible central offsets. The
only low-block lookup needed is fixed by the two coefficients, not by j. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Pair

variable {K J t : ℕ}

def member (D t : ℕ) := (76-t+D)*(76+t+D)

theorem form (D : ℕ) (bound : t ≤ 75) :
    member D t = (5776-t^2)+152*D+1*D^2 := by
  have sq : t^2 ≤ 5625 := Nat.pow_le_pow_left bound 2
  have id : (76-t)*(76+t)+t^2 = 5776 := by
    have eq := Nat.sub_add_cancel (show t≤76 by omega)
    nlinarith
  calc
    _ = (76-t)*(76+t) + (76-t+(76+t))*D + 1*D^2 := by unfold member;ring
    _ = _ := by rw [show 76-t+(76+t)=152 by omega,show (76-t)*(76+t)=5776-t^2 by omega]

theorem below (big : 5776 < 2^K) (j : ℕ) (bound : t ≤ 75) :
    member ((2^K)^(j+1)) t % 2^K = 5776-t^2 := by
  have d : 2^K ∣ (2^K)^(j+1) := by rw [pow_succ'];exact dvd_mul_right _ _
  have r : 2^K ∣ 1*((2^K)^(j+1))^2 := by
    rw [one_mul,pow_two]
    exact dvd_mul_of_dvd_left d _
  rw [form _ bound,Nat.add_mod,Nat.mod_eq_zero_of_dvd r,Nat.add_zero,Nat.mod_mod,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right d 152),Nat.add_zero,
    Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

theorem offsets (bound : t ≤ 75) : skew (5776-t^2) = t := by
  have h : t^2 ≤ 5776 := (Nat.pow_le_pow_left bound 2).trans (by decide)
  rw [skew,Nat.sub_sub_self h,Nat.sqrt_eq',min_eq_right bound]

theorem member_selected (big : 5776 < 2^K) (j : ℕ) (bound : t ≤ 75)
    (fit : member ((2^K)^(j+1)) t < (2^K)^J) :
    extract K J (member ((2^K)^(j+1)) t) = (2^K)^(j+1) := by
  have gap : j+1 < J := by
    by_contra! step
    have bad := Nat.pow_le_pow_right (by omega : 1 ≤ 2^K) step
    rw [form _ bound] at fit
    omega
  rw [form _ bound]
  exact selected (by omega) (by decide) (by omega) (by omega) j gap

theorem caught (big : 5776 < 2^K) (j : ℕ) (bound : t ≤ 75)
    (fit : member ((2^K)^(j+1)) t < (2^K)^J) (x : ℕ) (i : Slot) :
    rejectBit K J (member ((2^K)^(j+1)) t) x i = true := by
  rw [rejects_iff,first,second,member_selected big j bound fit,lo,hi,below big j bound,
    offsets bound]
  exact ⟨by positivity,dvd_refl _⟩

end BitRace.PowerClass.Stretch.Nineteen.Pair

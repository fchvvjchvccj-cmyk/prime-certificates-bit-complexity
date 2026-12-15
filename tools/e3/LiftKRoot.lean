import tools.e3.LiftKDigits
namespace BitRace.LiftK
variable {P k r l t : ℤ}
set_option maxHeartbeats 1000000
def delta (P t : ℤ) := (theta P t)^2-2*second P t
def guess (P t : ℤ) := (theta P t+((delta P t).toNat.sqrt:ℤ))/2

theorem discriminant (a : theta P t=low k r l) (b : second P t=high k r l) :
    second P t = 2*theta P t*k-2*k^2+l*(r-k) ∧
    delta P t = (2*k-theta P t)^2+2*l*(k-r) := by
  unfold delta
  rw [a,b];unfold low high;constructor <;> ring

theorem root (rp : 1≤r) (lp : 1≤l) (rl : 8*(r*l)<k)
    (a : theta P t=low k r l) (b : second P t=high k r l) :
    0≤delta P t ∧ 0≤guess P t-k ∧ 7*(guess P t-k)≤4*l := by
  have ll := le_mul_of_one_le_left (by omega : 0≤l) rp
  have rr := le_mul_of_one_le_right (by omega : 0≤r) lp
  have d := (discriminant a b).2
  let w := 2*k-theta P t
  have ht : k-l≤w := by
    unfold w;rw [a,low];linarith [show 0≤r*(r-1) from mul_nonneg (by omega) (by omega)]
  have g : w^2≤delta P t := by
    unfold w;rw [d];exact le_add_of_nonneg_right (mul_nonneg (by omega) (by omega))
  have p := (sq_nonneg w).trans g
  let s : ℤ := (delta P t).toNat.sqrt
  have ls : s*s ≤ delta P t := by
    have u := Nat.sqrt_le (delta P t).toNat
    have v : s*s ≤ ((delta P t).toNat:ℤ) := by unfold s;exact_mod_cast u
    omega
  have us : delta P t < (s+1)*(s+1) := by
    have u := Nat.lt_succ_sqrt (delta P t).toNat
    have v : ((delta P t).toNat:ℤ) < (s+1)*(s+1) := by
      unfold s
      simpa only [Nat.cast_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
        (show ((delta P t).toNat:ℤ)<↑((delta P t).toNat.sqrt.succ*(delta P t).toNat.sqrt.succ) by exact_mod_cast u)
    omega
  have sp : 0 ≤ s := by unfold s;positivity
  have ws : w ≤ s := by
    by_contra! hh
    have : (s+1)^2 ≤ w^2 := by gcongr;omega
    nlinarith
  have sw : 7*s ≤ 7*w+8*l := by
    have dd : delta P t=w^2+2*l*(k-r) := d
    by_contra! f
    have sq : (7*w+8*l)^2 < (7*s)^2 := by gcongr;omega
    nlinarith only [sq,ls,dd,mul_le_mul_of_nonneg_right ht (by omega : 0≤l),
      mul_lt_mul_of_pos_right (by omega : 8*l<k) (by omega : 0<l),show 0<l*r by positivity]
  change 0≤delta P t ∧ 0≤(theta P t+s)/2-k ∧ 7*((theta P t+s)/2-k)≤4*l
  unfold w at ws sw
  omega
end BitRace.LiftK

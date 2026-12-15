import tools.e3.LiftKScale
namespace BitRace.LiftK
variable {P k r l t : ℤ}
set_option maxHeartbeats 1200000
def bal (P a : ℤ) := (a+P/2)%P-P/2
def theta (P t : ℤ) := bal P t
def second (P t : ℤ) := bal P ((t-theta P t)/P)

theorem canonical {x y : ℤ} (_pp : 0<P) (h : -P<2*x ∧ 2*x<P) :
    bal P (x+P*y)=x := by
  unfold bal
  rw [show x+P*y+P/2=x+P/2+P*y by ring,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

def low (k r l : ℤ) := k+l-r*(r-1)
def high (k r l : ℤ) := k*l+r*l-2*k*r*(r-1)
def rest (P k r l : ℤ) := k^2*r*(1-r)+(2*k+P*k^2)*r*l

theorem exactDigits (pp : 0<P) (kp : 1≤k) (rp : 1≤r) (lp : 1≤l)
    (rl : 8*(r*l)<k) (kl : 8*(k*l)<P) (kr : 8*(k*r^2)<P)
    (eq : t=k+l+P*k*l+(1+P*k)^2*(r*(1-r)+P*r*l)) :
    theta P t=low k r l ∧ second P t=high k r l ∧
      t=theta P t+P*(second P t+P*rest P k r l) := by
  have ll := le_mul_of_one_le_left (by omega : 0≤l) rp
  have k1 := le_mul_of_one_le_right (by omega : 0≤k) lp
  have r2 := le_mul_of_one_le_left (sq_nonneg r) kp
  have w : 0≤r*(r-1) := mul_nonneg (by omega) (by omega)
  have a : -P<2*low k r l ∧ 2*low k r l<P := by unfold low;constructor <;> linarith
  have b : -P<2*high k r l ∧ 2*high k r l<P := by
    have g : 0≤k*(r*(r-1)) := mul_nonneg (by omega) w
    have u : 0≤k*r := by positivity
    unfold high
    constructor <;> linarith
  have d : t=low k r l+P*(high k r l+P*rest P k r l) := by
    rw [eq];unfold low high rest;ring
  have first : theta P t=low k r l := by rw [theta,d,canonical pp a]
  have last : second P t=high k r l := by
    rw [second,first,d,add_sub_cancel_left,Int.mul_ediv_cancel_left _ pp.ne',canonical pp b]
  exact ⟨first,last,by rw [first,last,d]⟩
end BitRace.LiftK

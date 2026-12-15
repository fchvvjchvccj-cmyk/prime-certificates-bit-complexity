import Mathlib

namespace BitRace.Fold
variable {P k l r m h θ : ℤ}
set_option maxHeartbeats 1600000

theorem bounds (pp : 32 ≤ P) (kp : 1 ≤ k) (lp : 1 ≤ l) (rp : 1 ≤ r)
    (size : 1024*(k^2*r*l)^2 < P^3) :
    4*k < P := by
  have g : k^2 ≤ k^2*r*l := le_trans (le_mul_of_one_le_right (sq_nonneg k) rp)
    (le_mul_of_one_le_right (by positivity) lp)
  have y : 1024*(k^2)^2 < P^3 := lt_of_le_of_lt (by gcongr) size
  by_contra! a
  have b : P^4 ≤ (4*k)^4 := by gcongr
  nlinarith only [y,b,mul_le_mul_of_nonneg_right pp (show 0≤P^3 by positivity)]

theorem lastDigit (pp : 32 ≤ P) (kp : 1 ≤ k) (lp : 1 ≤ l) (rp : 1 ≤ r)
    (size : 1024*(k^2*r*l)^2 < P^3) (small : 32*(r*l)<P)
    (th : 2*θ=P+2) (first : r*(r-1)=P*h+k+l-θ)
    (lo : P ≤ 4*m) (hi : 4*m ≤ 3*P)
    (second : P ∣ m-(-h-2*k^2-k*l+2*k+r*l)) : False := by
  have kl := bounds pp kp lp rp size
  have lb := le_mul_of_one_le_left (by omega : 0 ≤ l) rp
  have rb := le_mul_of_one_le_right (by omega : 0 ≤ r) lp
  have hp : 1 ≤ h := by
    by_contra! e
    have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ P) (by omega : h ≤ 0)
    nlinarith only [pp,this,first,rp,kl,lb,small,th,mul_nonneg (by omega : 0 ≤ r) (by omega : 0 ≤ r-1)]
  have r2 : P < 2*r^2 := by
    nlinarith only [first,kp,lp,rp,th,le_mul_of_one_le_right (by omega : 0 ≤ P) hp]
  have hb : 1024*h < 1024+P := by
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ P)
    have rr : (32*r)^2<P^2 := by gcongr;omega
    nlinarith only [first,rr,th,rp,pp,kp,lp]
  have mid : 16*(k^2*l)<P := by
    by_contra! e
    have w : P^2 ≤ (16*(k^2*l))^2 := by gcongr
    nlinarith only [size,mul_le_mul_of_nonneg_right w (sq_nonneg r),
      mul_lt_mul_of_pos_right r2 (show 0<P^2 by positivity),show 0<P^3 by positivity]
  have k2 := le_mul_of_one_le_right (sq_nonneg k) lp
  have ks : k≤k^2 := by nlinarith
  have w := mul_le_mul_of_nonneg_right ks (by omega : 0≤l)
  have kw : 0≤k*l := by positivity
  obtain ⟨z,hz⟩ := second
  rcases le_or_gt z 0 with a|a
  · have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤P) a
    omega
  · have := le_mul_of_one_le_right (by omega : 0≤P) (by omega : 1≤z)
    omega

theorem carry (pp : 32 ≤ P) (kp : 1 ≤ k) (lp : 1 ≤ l) (rp : 1 ≤ r)
    (size : 1024*(k^2*r*l)^2 < P^3) (small : 32*(r*l)<P)
    (th : 2*θ=P+2) (lo : P ≤ 4*m) (hi : 4*m ≤ 3*P)
    (z : ℤ) (eq : θ+P*m+P^2*z=k+l+P*k*l+(1+P*k)^2*(r*(1-r)+P*r*l)) : False := by
  let h := -m-P*z+k*l+r*l+(2*k+P*k^2)*(r*(1-r)+P*r*l)
  have one : r*(r-1)=P*h+k+l-θ := by unfold h;linear_combination eq
  apply lastDigit pp kp lp rp size small th one lo hi
  refine ⟨-z+k+2*k*(r*l-h)+k^2*(r*(1-r)+P*r*l),?_⟩
  have hh : m = -h-P*z+k*l+r*l+(2*k+P*k^2)*(r*(1-r)+P*r*l) := by unfold h;ring
  linear_combination hh - 2*k*one + k*th
end BitRace.Fold

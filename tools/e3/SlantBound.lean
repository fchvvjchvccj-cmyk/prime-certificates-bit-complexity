import Mathlib

namespace BitRace.Slant

theorem active (u w d κ a : ℚ) (hu : 1/4 ≤ u) (hm : u ≤ 751/1000)
    (hw : 0 ≤ w) (hs : w ≤ 1501/1000-2*u) (hd : 5/2+u ≤ d)
    (ha : a*u=1+w) (hk : κ=2+u+w-a) (hp : 0 < κ) :
    d^2 ≥ (2+u+w+a)*κ ∧ (1+u-w)*d ≥ 2*(1+u)*κ := by
  have h0 : 2/5 < u := by
    by_contra! h
    nlinarith [mul_nonneg hw (show 0 ≤ 1-u by linarith),
      mul_pos hp (show 0 < u by linarith),congrArg (fun z => z*u) hk]
  have h1 : κ*u ≤ 2*u+u^2-1 := by
    nlinarith [mul_nonneg hw (show 0 ≤ 1-u by linarith),congrArg (fun z => z*u) hk]
  have h2 : κ ≤ 2*u := by nlinarith [sq_nonneg (u-1)]
  have h3 : 2+u+w+a ≤ 2*(2+u+w) := by linarith
  by_cases h : u ≤ 1/2
  · have hs' : κ ≤ 1/2 := by nlinarith
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ 7-(2+u+w+a) by linarith) hp.le]
    · nlinarith [mul_nonneg (show 0 ≤ 1+u-w-69/100 by linarith)
        (show 0 ≤ d-29/10 by linarith)]
  · have hs' : κ ≤ 29/20 := by nlinarith [sq_nonneg (u-751/1000)]
    have h4 : κ ≤ 2*u-1/20 := by
      nlinarith [sq_nonneg (u-751/1000)]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ 61/10-(2+u+w+a) by linarith) hp.le]
    · have hh : (1+u)*w ≤ (1+u)*(1501/1000-2*u) := by nlinarith
      have h5 : 3*(1+u-w) ≥ (1+u)*(4*u-1/10) := by
        nlinarith [mul_nonneg (show 0 ≤ u-1/2 by linarith)
          (show 0 ≤ 3/4-u+1/1000 by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ 1+u-w by linarith) (show 0 ≤ d-3 by linarith)]

theorem absorb (d κ b D A u w X q j h : ℚ)
    (hd : 0 < d) (hk : 0 < κ) (hj : 0 ≤ q-j) (hx : 0 ≤ X)
    (h1 : b*D*κ ≤ d^2) (h2 : 2*A*κ ≤ (A-w)*d) (hb : b*u=A)
    (hu : 0 < u) (hh : d*h ≤ b*(X+D*(q-j))) :
    κ*h ≤ (A-w)/(2*u)*X+d*(q-j) := by
  field_simp
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*u*κ by positivity),
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2*u*(q-j) by positivity),
    mul_le_mul_of_nonneg_right h2 hx,congrArg (fun z => 2*z*κ*X) hb]

theorem leading (f B k a l v H b t : ℚ) (hf : 2 ≤ f)
    (h : f*(f+t) ≤ B*(f-1)) (he : a ≤ k)
    (hd : (f-1)*l ≤ H) (hn : (k-a)*B ≤ H+l)
    (ht : t ≤ 1) (ha : 0 ≤ a) (hv : b+a ≤ v) :
    (f+t)*k+b ≤ f*a+H+v := by
  have m : (f+t)*(k-a) ≤ H := by
    apply le_of_mul_le_mul_left _ (show 0 < f by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr he),
      mul_le_mul_of_nonneg_right hn (show 0 ≤ f-1 by linarith),hd]
  nlinarith

end BitRace.Slant

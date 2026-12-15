import EcMap
namespace BitRace.Ec

def nr (a b : ℤ) := a^2-a*b+b^2
theorem mult (a b c d : ℤ) :
    nr (a*c-b*d) (a*d+b*c-b*d) = nr a b * nr c d := by unfold nr; ring

theorem piNorm (h : ℤ) : nr (1-h^2) (-h^2) = h^4-h^2+1 := by unfold nr; ring

theorem coord (a b : ℤ) : 3*b^2 ≤ 4*nr a b := by
  unfold nr
  nlinarith [sq_nonneg (2*a-b)]

theorem unitGap (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : 1 ≤ nr a b := by
  have z := coord a b
  by_cases hb : b=0
  · have u := h.resolve_right (not_not.mpr hb)
    unfold nr
    rw [hb]
    nlinarith [show 0<a^2 from sq_pos_of_ne_zero u]
  · have : 0<b^2 := sq_pos_of_ne_zero hb
    omega

theorem close (a b k : ℤ) (hk : 1 ≤ k) (h : a ≠ 0 ∨ b ≠ 0) :
    (k-1)^2 ≤ nr (1+k*a) (k*b) := by
  have u := unitGap a b h
  have q : 0 ≤ nr (a+1) b := by have := coord (a+1) b; nlinarith [sq_nonneg b]
  have v := mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) (show 0≤k by omega)) (sub_nonneg.mpr u)
  unfold nr at *
  nlinarith [mul_nonneg (show 0≤k by omega) q]

theorem direct (a b c d k n : ℤ) (hk : 1 ≤ k)
    (x : a ≠ 0 ∨ b ≠ 0) (y : c ≠ 0 ∨ d ≠ 0)
    (fac : nr (1+k*a) (k*b) * nr (1+k*c) (k*d) = n)
    (size : n < (k-1)^4) : False := by
  have h := mul_le_mul (close a b k hk x) (close c d k hk y)
    (sq_nonneg _) ((sq_nonneg _).trans (close a b k hk x))
  nlinarith

theorem sumBound {x y s d k v : ℝ} (hx : 1≤x) (hy : 1≤y)
    (hd : d=x*y) (hs : s≤x+y) (h : k*d≤v+s) (hk : 1≤k) :
    (k-1)*s≤k+v := by
  have i : s≤d+1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  nlinarith [mul_le_mul_of_nonneg_left i (show 0≤k by linarith)]

theorem window {k v s : ℝ} (hk : 9 ≤ k) (h : (k-1)*s≤k+v) (hv : v≤k^2) :
    s ≤ k+3 := by
  by_contra! e
  nlinarith [mul_lt_mul_of_pos_left e (show 0<k-1 by linarith)]

theorem cover {u v : ℕ} (h : v≤3*u^2) : v^4≤(9*u^4)^2 := by
  calc
    _ ≤ (3*u^2)^4 := Nat.pow_le_pow_left h _
    _ = _ := by ring

theorem sample {s : ℝ} (h : (589824-1)*s≤589824+(355:ℝ)^4)
    (g : 109777 ≤ s) : False := by linarith

end BitRace.Ec

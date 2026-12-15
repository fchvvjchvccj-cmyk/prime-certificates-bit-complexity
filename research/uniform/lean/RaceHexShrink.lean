import RaceHexFourier

/-! 三个单位方向试减。用线性比较代替变除数的取整。 -/
namespace BitRace.Hex
def N (a b : ℤ) := a^2-a*b+b^2
def H (a b : ℤ) := max |a| (max |b| |a-b|)

theorem bounds (a b : ℤ) : 3*(H a b)^2≤4*N a b ∧ N a b≤(H a b)^2 := by
  have t : |a|≤H a b := le_max_left ..
  have u : |b|≤H a b := (le_max_left ..).trans (le_max_right ..)
  have v : |a-b|≤H a b := (le_max_right ..).trans (le_max_right ..)
  unfold N
  constructor
  · unfold H
    rcases le_total |a| (max |b| |a-b|) with g|g
    · rw [max_eq_right g]
      rcases le_total |b| |a-b| with h|h
      · rw [max_eq_right h,sq_abs];nlinarith [sq_nonneg (a+b)]
      · rw [max_eq_left h,sq_abs];nlinarith [sq_nonneg (2*a-b)]
    · rw [max_eq_left g,sq_abs];nlinarith [sq_nonneg (2*b-a)]
  · by_cases h : a*b≤0
    · have e := sq_le_sq.mpr (show |a-b|≤|H a b| from v.trans (le_abs_self _))
      nlinarith
    have f := sq_le_sq.mpr (show |a|≤|H a b| from t.trans (le_abs_self _))
    have g := sq_le_sq.mpr (show |b|≤|H a b| from u.trans (le_abs_self _))
    by_cases j : a*b≤a^2
    · by_cases l : b^2≤a*b
      · linarith
      rcases le_total 0 a with r|r <;> rcases le_total 0 b with s|s <;>
        rcases le_total a b with m|m <;> nlinarith
    · linarith

theorem best (a b c d : ℤ) :
    let h := max (N a b) (N c d)
    N (a-c) (b-d)≤h ∨ N (a+d) (b-c+d)≤h ∨ N (a+c-d) (b+c)≤h := by
  dsimp
  have e (x : ℤ) :
      let u := N (a-c) (b-d)-x
      let v := N (a+d) (b-c+d)-x
      let w := N (a+c-d) (b+c)-x
      u*v+v*w+w*u=3*((N a b+N c d-x)^2-N a b*N c d) := by
    unfold N;dsimp;ring
  by_contra! bad
  have f := e (max (N a b) (N c d))
  dsimp at f
  have g := mul_pos (sub_pos.mpr bad.1) (sub_pos.mpr bad.2.1)
  have h := mul_pos (sub_pos.mpr bad.2.1) (sub_pos.mpr bad.2.2)
  have i := mul_pos (sub_pos.mpr bad.2.2) (sub_pos.mpr bad.1)
  have lo (a b : ℤ) : 0≤N a b := by unfold N;nlinarith [sq_nonneg (a-b)]
  have r : (N a b+N c d-max (N a b) (N c d))^2≤N a b*N c d := by
    rcases le_total (N a b) (N c d) with z|z
    · rw [max_eq_right z,add_sub_cancel_right,sq]
      exact mul_le_mul_of_nonneg_left z (lo a b)
    · rw [max_eq_left z,add_sub_cancel_left,sq]
      exact mul_le_mul_of_nonneg_right z (lo c d)
  linarith

theorem contract {a b c d x y : ℤ} (gt : H c d≤H a b)
    (choice : N (x+y) (2*y-x)≤ max (N a b) (N c d)) :
    3*H x y≤2*H a b := by
  have p (u v : ℤ) : 0≤H u v := (abs_nonneg u).trans (le_max_left ..)
  have h : max (N a b) (N c d)≤(H a b)^2 :=
    max_le (bounds a b).2 ((bounds c d).2.trans (by nlinarith [p c d]))
  rw [show N (x+y) (2*y-x)=3*N x y by unfold N;ring] at choice
  nlinarith [(bounds x y).1,p a b,p x y]

end BitRace.Hex

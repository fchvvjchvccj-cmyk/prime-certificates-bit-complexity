import HiddenCapture

/-! 两层二十五维窗口，全部按整数指数计。 -/
namespace BitRace.Hidden
set_option exponentiation.threshold 1024

theorem roughWindow {C H b l h : ℕ} (wide : 769 ≤ b)
    (lo : 2^(b-1) ≤ C) (step : 256*h ≤ b+255)
    (start : 10*l ≤ 3*b) (strong : C^2 ≤ H^9) :
    25^25*2^300*(2^(b-l))^56*(2^(l+h))^306 < H^600 := by
  have hn : 25^25*2^300*(2^(b-l))^56*(2^(l+h))^306 <
      2^(417+(b-l)*56+(l+h)*306) := by
    rw [pow_add 2 (417+_),pow_add 2 417,pow_mul,pow_mul]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have z : 3*(417+(b-l)*56+(l+h)*306) ≤ 400*(b-1) := by omega
  have h3 : (2^(417+(b-l)*56+(l+h)*306))^3 ≤ (H^600)^3 := by
    rw [← pow_mul,← pow_mul]
    calc
      _ ≤ 2^((b-1)*400) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^(b-1))^400 := by rw [pow_mul]
      _ ≤ C^400 := Nat.pow_le_pow_left lo _
      _ = (C^2)^200 := by rw [← pow_mul]
      _ ≤ (H^9)^200 := Nat.pow_le_pow_left strong _
      _ = _ := by rw [← pow_mul]
  exact hn.trans_le (le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h3)

theorem finalWindow {C F b g h : ℕ} (wide : 769 ≤ b)
    (lo : 2^(b-1) ≤ C) (step : 256*h ≤ g+255)
    (bits : 4*g ≤ 5*b+8) (strong : C ≤ F^4) :
    25^25*2^300*C^56*(2^(g+h))^156 < F^600*C^105 := by
  have h1 : 25^25*2^300*(2^(g+h))^156 < C^199 := by
    calc
      _ < 2^(417+(g+h)*156) := by
        rw [pow_add 2 417,pow_mul]
        exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ ≤ 2^((b-1)*199) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^(b-1))^199 := by rw [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left lo _
  rw [mul_right_comm _ (C^56)]
  have cp : 0 < C := (by positivity : 0 < 2^(b-1)).trans_le lo
  refine (Nat.mul_lt_mul_of_pos_right h1 (show 0 < C^56 by positivity)).trans_le ?_
  rw [← pow_add,show 199+56=150+105 by decide,pow_add]
  apply Nat.mul_le_mul_right
  exact (Nat.pow_le_pow_left strong 150).trans_eq (by rw [← pow_mul])

theorem lengthTransfer {n C F b g : ℕ} (ng : 1 ≤ g) (lo : 2^(g-1) ≤ n)
    (hi : C < 2^b) (split : n+1=F*C) (small : F^4 < 16*C) :
    4*g ≤ 5*b+8 := by
  have y : 2^((g-1)*4) < (2:ℕ)^(4+b*5) := by
    calc
      _ ≤ n^4 := by rw [pow_mul]; exact Nat.pow_le_pow_left lo 4
      _ < (F*C)^4 := Nat.pow_lt_pow_left (by omega) (by decide)
      _ = F^4*C^4 := mul_pow _ _ _
      _ ≤ (16*C)*C^4 := Nat.mul_le_mul_right _ small.le
      _ = 2^4*C^5 := by ring
      _ ≤ _ := by
        rw [pow_add,pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi.le _)
  have z := (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)).mp y
  omega

theorem optimum {f u c v : ℝ} (cp : 0 < c) :
    f+2*v*u-c*v^2 = f+u^2/c-c*(v-u/c)^2 := by
  field_simp
  ring

theorem asym {a z : ℝ} :
    (1-a)*z^2+a*(1-z)^2=a*(1-a)+(z-a)^2 := by ring

end BitRace.Hidden

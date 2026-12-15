import HiddenWindows
namespace BitRace.Crush
set_option exponentiation.threshold 2048

theorem grid13 {C P b l h : ℕ} (wide : 769 ≤ b)
    (lo : 2^(b-1) ≤ C) (step : 256*h ≤ b+255)
    (start : 32*l ≤ 9*b) (strong : C^2 ≤ P^9) :
    13^13*2^78*(2^(b-l))^12*(2^(l+h))^90 < P^156 := by
  have hn : 13^13*2^78*(2^(b-l))^12*(2^(l+h))^90 <
      2^(127+(b-l)*12+(l+h)*90) := by
    rw [pow_add 2 (127+_),pow_add 2 127,pow_mul,pow_mul]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have h3 : (2^(127+(b-l)*12+(l+h)*90))^3 ≤ (P^156)^3 := by
    rw [← pow_mul,← pow_mul]
    calc
      _ ≤ 2^((b-1)*104) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ C^104 := by rw [pow_mul]; exact Nat.pow_le_pow_left lo _
      _ = (C^2)^52 := by rw [← pow_mul]
      _ ≤ (P^9)^52 := Nat.pow_le_pow_left strong _
      _ = _ := by rw [← pow_mul]
  exact hn.trans_le (le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h3)

theorem budget {C P e d : ℕ} (size : 2^768 ≤ C)
    (sc : C^2 ≤ P^9) (rough : C^9 < e^32) (pd : P ≤ d) :
    4*(6*C+1) ≤ P*e^2*d := by
  have a : 0 < C := by omega
  have h : 25^144 ≤ C := le_trans (by decide) size
  have t : (4*(6*C+1))^144 ≤ (P*e^2*d)^144 := by
    calc
      _ ≤ (25*C)^144 := Nat.pow_le_pow_left (by omega) _
      _ ≤ C*C^144 := by rw [mul_pow];gcongr
      _ = (C^2)^32*(C^9)^9 := by rw [← pow_mul,← pow_mul,← pow_add,← pow_succ']
      _ ≤ (P^9)^32*(e^32)^9 := by gcongr
      _ = (P*e^2*P)^144 := by rw [← pow_mul,← pow_mul,mul_right_comm,← pow_two,mul_pow,← pow_mul,← pow_mul]
      _ ≤ _ := by gcongr
  exact le_of_pow_le_pow_left₀ (by decide : 144≠0) (by positivity) t
end BitRace.Crush

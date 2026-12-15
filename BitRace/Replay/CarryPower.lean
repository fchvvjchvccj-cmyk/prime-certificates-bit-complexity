import BitRace.Replay.CarryEquation

/-! 对稀疏二进制输入，一般三次式只剩 L=4 这一种例外。
    参数 k 不必是奇数，认证整段二部之后由该形状排除合数。 -/

namespace BitRace.ShortOrder.Carry

open Replay.Composite

variable {n x m k t : ℕ}

theorem odd_div (ho : Odd x) (hd : x ∣ 2^t) : x = 1 :=
  ((Nat.coprime_two_right.mpr ho).pow_right t).eq_one_of_dvd hd

theorem binary_probe : Probe (2^t) ↔ t = 2 := by
  constructor
  · rintro ⟨x,hx,eq⟩
    have s : x ∣ 2^t := by rw [eq,sq,mul_assoc]; exact dvd_mul_right _ _
    have d : x-1 ∣ 2^t := by rw [eq]; exact dvd_mul_left _ _
    have no : ¬ Odd x := fun h => by have := odd_div h s;omega
    rw [Nat.odd_iff] at no
    have one := odd_div (Nat.odd_iff.mpr (by omega)) d
    rw [show x = 2 by omega] at eq
    exact (Nat.pow_right_injective (by decide : 1 < (2:ℕ))) (by simpa using eq)
  · rintro rfl
    exact ⟨2,le_rfl,rfl⟩

def sparse (m k : ℕ) := 2^m*(2^k+1)+1

theorem shallow (h : k ≤ 2*m) :
    ¬ Visible (sparse m k) (2^m) := by
  by_cases lowk : k < m
  · intro v
    obtain ⟨x,y,hx,hy,prod⟩ := split_visible (show sparse m k = _ from rfl) v
    have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) lowk
    have eq : 2^k+1 = 2^m*(x*y)+(x+y) := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^m)
      unfold sparse at prod
      nlinarith only [prod]
    have := Nat.le_mul_of_pos_right (2^m) (Nat.mul_pos hx (hx.trans_le hy))
    omega
  have he : sparse m k = 2^m*(2^m*2^(k-m)+1)+1 := by
    rw [sparse,← pow_add, Nat.add_sub_of_le (by omega : m ≤ k)]
  exact low (by positivity) he (Nat.pow_le_pow_right (by decide) (by omega))

theorem deep (hm : 0 < m) (lo : 2*m ≤ k) (hi : 2*k ≤ 5*m) :
    Visible (sparse m k) (2^m) ↔ k = 2*m+2 := by
  have he : sparse m k = 2^m*(2^m*(2^m*2^(k-2*m))+1)+1 := by
    rw [sparse,← pow_add,← pow_add,show m+(m+(k-2*m))=k by omega]
  have small : (2^(k-2*m))^2 ≤ 2^m := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have ev : Even (2^m) := even_two.pow_of_ne_zero hm.ne'
  rw [visible_iff (by positivity) ev he small,binary_probe]
  omega

theorem exception (hm : 0 < m) (hi : 2*k ≤ 5*m) :
    Visible (sparse m k) (2^m) ↔ k = 2*m+2 := by
  rcases le_total (2*m) k with ge | le
  · exact deep hm ge hi
  exact iff_of_false (shallow le) (by omega)

theorem avoid (hm : 0 < m) (odd : Odd k) (hi : 2*k ≤ 5*m) :
    ¬ Visible (sparse m k) (2^m) := by
  rw [exception hm hi]
  rw [Nat.odd_iff] at odd
  omega

end BitRace.ShortOrder.Carry

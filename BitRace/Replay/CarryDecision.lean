import BitRace.Replay.CarryPower
import BitRace.Replay.Mirror

/-! 稀疏输入的负半幂充分判据。窗口允许跨过立方界。
    已知 Jacobi 符号为负一的底数时得到确定性分支。 -/

namespace BitRace.ShortOrder.Carry

open Replay.Composite Replay.Mirror

variable {n m k r a : ℕ}

theorem force (hm : 0 < m) (hn : 2 < n) (eq : n = 2^m*(2^k+1)+1)
    {x : ZMod n} (neg : x^((n-1)/2) = -1) (no : ¬ Visible n (2^m)) : n.Prime := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have half : (n-1)/2 = (2^k+1)*2^r := by
    rw [pow_succ',mul_assoc] at eq
    rw [mul_comm (2^k+1)]
    omega
  rw [half,pow_mul] at neg
  by_contra bad
  exact no (visible_power Nat.prime_two eq (witness hn neg) bad)

theorem size (hm : 0 < m) (eq : n = sparse m k) : 2 < n := by
  have ff := Nat.one_lt_two_pow hm.ne'
  unfold sparse at eq
  have := Nat.le_mul_of_pos_right (2^m) (by positivity : 0 < 2^k+1)
  omega

theorem sound (hm : 0 < m) (hi : 2*k ≤ 5*m) (ne : k ≠ 2*m+2) (eq : n = sparse m k)
    {x : ZMod n} (neg : x^((n-1)/2) = -1) : n.Prime := by
  apply force hm (size hm eq) (k := k) eq neg
  rw [eq,exception hm hi]
  exact ne

theorem negative_iff (hm : 0 < m) (hi : 2*k ≤ 5*m) (ne : k ≠ 2*m+2)
    (eq : n = sparse m k) (jac : jacobiSym (a:ℤ) n = -1) :
    (a : ZMod n)^((n-1)/2) = -1 ↔ n.Prime := by
  refine ⟨fun neg => sound hm hi ne eq neg,fun hp => ?_⟩
  have even : Even (2^m) := even_two.pow_of_ne_zero hm.ne'
  have ho : Odd n := by
    rw [eq,sparse,Nat.odd_iff]
    have := Nat.even_iff.mp (even.mul_right (2^k+1))
    omega
  have := Nat.odd_iff.mp ho
  rw [show (n-1)/2 = n/2 by omega,← PlusTrace.Prefix.euler hp,jac,Int.cast_neg,Int.cast_one]

theorem direct (hm : 2 ≤ m) (hi : 2*k ≤ 5*m) (ne : k ≠ 2*m+2) (eq : n = sparse m k)
    (pick : choose (n%120) = some a) :
    (a : ZMod n)^((n-1)/2) = -1 ↔ n.Prime := by
  rw [mod_table] at pick
  have h4 : 4 ∣ n-1 := by
    rw [eq,sparse,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hm) _
  exact negative_iff (by omega) hi ne eq (choose_neg (by have := size (by omega) eq;omega) pick)

/-- 例外形状甚至不必计算半幂。 -/
theorem composite (hm : 0 < m) (eq : n = sparse m (2*m+2)) : ¬ n.Prime := by
  have x : 2^m*2+1 < n := by
    have h := Nat.one_lt_two_pow (by omega : 2*m+2 ≠ 0)
    have h₂ := Nat.mul_lt_mul_of_pos_left (show 2 < 2^(2*m+2)+1 by omega)
      (by positivity : 0 < 2^m)
    rw [eq,sparse]
    omega
  have dv : 2^m*2+1 ∣ n := by
    refine ⟨2^m*(2*2^m-1)+1,?_⟩
    rw [eq,sparse,pow_add,mul_comm 2 m,pow_mul]
    have hh := Nat.sub_add_cancel (by have := Nat.two_pow_pos m;omega : 1 ≤ 2*2^m)
    nlinarith only [congrArg (fun v => (2^m*2+1)*(2^m*v)) hh]
  intro hp
  rcases (Nat.dvd_prime hp).mp dv with h|h
  · have := Nat.two_pow_pos m;omega
  · omega

end BitRace.ShortOrder.Carry

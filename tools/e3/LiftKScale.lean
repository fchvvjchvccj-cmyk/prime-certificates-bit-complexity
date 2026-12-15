import Mathlib
namespace BitRace.LiftK
set_option maxHeartbeats 2000000
variable {n P k r l : ℕ}

theorem narrow {a : ℕ} (pp : 2^192 ≤ P) (h : a^64 < P^63) : 8*a<P := by
  have pos : 0<P := by omega
  have b : (8*a)^64 < P^64 := by
    rw [mul_pow]
    exact (Nat.mul_lt_mul_of_pos_left h (by decide)).trans_le (by
      rw [show P^64=P*P^63 by ring]
      exact Nat.mul_le_mul_right _ (by norm_num;omega))
  exact lt_of_not_ge fun v => b.not_ge (Nat.pow_le_pow_left v _)

theorem scale (pp : 2^192 ≤ P) (_kp : 1≤k) (rp : 1≤r) (lp : 1≤l)
    (bound : (k^2*r*l)^64<P^66) (big : P^23≤k^64) :
    (r*l)^64<P^20 ∧ 8*(r*l)<k ∧ 8*(k*l)<P ∧ 8*(k*r^2)<P := by
  have pos : 0<P := by omega
  have u : (r*l)^64<P^20 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤P^46)
    calc
      _ ≤ (k^2*r*l)^64 := by
        rw [mul_assoc (k^2),mul_pow (k^2),← pow_mul,show 2*64=64*2 by decide,pow_mul]
        exact Nat.mul_le_mul_right _ (by rw [show 46=23*2 by decide,pow_mul];gcongr)
      _ < _ := bound
      _ = _ := by rw [← pow_add]
  have a : (8*(r*l))^64 < k^64 := by
    rw [mul_pow]
    refine (Nat.mul_lt_mul_of_pos_left u (by decide)).trans_le (le_trans ?_ big)
    rw [show 23=3+20 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num;omega : 8^64 ≤ P)
      (by simpa using Nat.pow_le_pow_right (n:=P) pos (by decide : 1≤3)))
  have v : (k*l)^64 < P^43 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤P^23)
    calc
      _ ≤ k^64*(k*l)^64 := Nat.mul_le_mul_right _ big
      _ ≤ (k^2*r*l)^64 := by
        rw [← mul_pow,← mul_assoc,← sq]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (le_mul_of_one_le_right (Nat.zero_le _) rp)) _
      _ < _ := bound
      _ = _ := by rw [← pow_add]
  have w : (k*r^2)^64<P^63 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤P^69)
    calc
      _ ≤ (k^3)^64*(k*r^2)^64 := Nat.mul_le_mul_right _ (by
        rw [show 69=23*3 by decide,pow_mul,← pow_mul k,show 3*64=64*3 by decide,pow_mul k];gcongr)
      _ ≤ ((k^2*r*l)^64)^2 := by
        rw [← mul_pow,← pow_mul,show 64*2=2*64 by decide,pow_mul]
        exact Nat.pow_le_pow_left (by rw [show k^3*(k*r^2)=(k^2*r)^2 by ring]
                                      exact Nat.pow_le_pow_left (le_mul_of_one_le_right (Nat.zero_le _) lp) _) _
      _ < (P^66)^2 := Nat.pow_lt_pow_left bound (by decide)
      _ = _ := by rw [← pow_mul,← pow_add]
  exact ⟨u,lt_of_not_ge fun b => a.not_ge (Nat.pow_le_pow_left b _),
    narrow pp (v.trans_le (Nat.pow_le_pow_right pos (by decide))),narrow pp w⟩
end BitRace.LiftK

import tools.e3.JointTri
namespace BitRace.JointGrid
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 200000
theorem margin {j a b : ℕ} (start : 192≤j) (upper : 2*a≤j+j/64)
    (width : b≤a+j/192) :
    125*69+130*(11*j)+3000*b+500*(j+j/64-2*a)<2000*(j+a) := by
  omega

theorem height {C j a b : ℕ} (start : 192≤j) (upper : 2*a≤j+j/64)
    (width : b≤a+j/192) (cb : C^2≤2^(11*j)) :
    125^125*(2:ℕ)^(62*125)*(C^130*(2^b)^1500*(2^(j+j/64-2*a))^250)^2 <
    ((2^j*2^a)^8)^250 := by
  have h := margin start upper width
  have z : 125^125*(2:ℕ)^(62*125) ≤ 2^(125*69) := by
    calc
      _ ≤ (2^7)^125*2^(62*125) := by gcongr;decide
      _ = _ := by rw [← pow_mul,← pow_add]
  calc
    _ ≤ 2^(125*69)*((2^(11*j))^130*((2^b)^1500)^2*((2^(j+j/64-2*a))^250)^2) := by
      rw [mul_pow,mul_pow,show (C^130)^2=(C^2)^130 by ring]
      gcongr
    _ < _ := by
      rw [← pow_add (2:ℕ) j a]
      repeat first | rw [← pow_mul] | rw [← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      omega

theorem rangeBound {P k l a b j : ℕ} (pp : P=2^j)
    (kp : 2^a≤k) (lp : 1≤l) (bd : k^2*l≤P*2^(j/64))
    (step : j/192≤b-a) (_small : a≤b) (start : 192≤j) :
    2*a≤j+j/64 ∧ l≤2^(j+j/64-2*a) ∧ b-a>0 := by
  have h : 2^(2*a)*l≤2^(j+j/64) := by
    rw [mul_comm 2 a,pow_mul,pow_add,← pp]
    exact le_trans (by gcongr) bd
  have h' : 2*a≤j+j/64 := by
    have f := (le_mul_of_one_le_right (Nat.zero_le (2^(2*a))) lp).trans h
    exact le_of_not_gt fun u => f.not_gt (Nat.pow_lt_pow_right (by decide) u)
  refine ⟨h',?_,by omega⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0<2^(2*a))
  rw [← pow_add, Nat.add_sub_of_le h']
  exact h
end BitRace.JointGrid

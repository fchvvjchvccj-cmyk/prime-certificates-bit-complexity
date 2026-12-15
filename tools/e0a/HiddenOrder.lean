import HiddenTrace

/-! 同一局部根的实际阶与互补因子方向。 -/
namespace BitRace.Hidden
variable {K : Type*} [Field K]

theorem top {z y : K} {k : ℕ} (rel : z*y=z^2+1)
    (cp : ((2*k+1:ℕ):K) ≠ 0) (test : W y k=0) :
    z^(2*k+1) = -1 ∧ z^2 ≠ 1 := by
  have a := identity rel k
  rw [test,mul_zero] at a
  refine ⟨by linear_combination -a,?_⟩
  intro h
  rcases sq_eq_one_iff.mp h with hz | hz
  · rw [hz] at rel
    have e : y=2 := by linear_combination rel
    rw [e,atTwo] at test
    exact one_ne_zero test
  · rw [hz] at rel
    have e : y= -2 := by linear_combination -rel
    rw [e,atNegTwo] at test
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) cp) test

theorem evenForce {x : K} {s C : ℕ} (odd : (-1:K) ≠ 1)
    (neg : (x^(2^s))^C= -1) (miss : (x^(2^s))^2 ≠ 1) :
    ∃ e : ℕ, 1 < e ∧ e ∣ C ∧ orderOf x = 2^(s+1)*e := by
  have pos : 0 < C := Nat.pos_of_ne_zero (by intro h; rw [h,pow_zero] at neg; exact odd neg.symm)
  have h : x^(2^(s+1)*C)=1 := by
    rw [pow_succ,mul_right_comm, pow_mul, pow_mul,neg]; ring
  obtain ⟨m,hm⟩ := orderOf_dvd_of_pow_eq_one h
  have cn : Nat.Coprime 2 m := by
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
    rintro ⟨j,eq⟩
    have ej : 2^s*C = orderOf x*j := by
      rw [eq,pow_succ] at hm
      nlinarith
    rw [← pow_mul,ej,pow_mul,pow_orderOf_eq_one,one_pow] at neg
    exact odd neg.symm
  have fd := (cn.pow_left (s+1)).dvd_of_dvd_mul_right
    (show 2^(s+1) ∣ orderOf x*m by rw [← hm]; exact dvd_mul_right _ _)
  obtain ⟨e,he⟩ := fd
  have hC : C=e*m := by
    rw [he,mul_assoc] at hm
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hm
  refine ⟨e,?_,⟨m,hC⟩,he⟩
  have ep := Nat.pos_of_mul_pos_right (show 0 < e*m by omega)
  by_contra! h1
  rw [show e=1 by omega,mul_one,pow_succ] at he
  apply miss
  rw [← pow_mul,← he,pow_orderOf_eq_one]

theorem traceOrder {x v : K} {s k : ℕ} (unit : x*v=1)
    (odd : (-1:K) ≠ 1) (cp : ((2*k+1:ℕ):K) ≠ 0)
    (test : W (D (x+v) (2^s)) k=0) :
    ∃ e : ℕ, 1 < e ∧ e ∣ 2*k+1 ∧ orderOf x = 2^(s+1)*e := by
  rw [traceD unit] at test
  have rel : x^(2^s)*(x^(2^s)+v^(2^s))=(x^(2^s))^2+1 := by
    rw [mul_add,← mul_pow x v,unit,one_pow,sq]
  exact evenForce odd (top rel cp test).1 (top rel cp test).2

theorem sign {x v : K} {p : ℕ} [Fact p.Prime] [CharP K p]
    (unit : x*v=1) (stable : (x+v)^p=x+v) :
    orderOf x ∣ p-1 ∨ orderOf x ∣ p+1 := by
  have hp := (Fact.out : Nat.Prime p).pos
  rw [add_pow_char] at stable
  have e : x^p*v^p=1 := by rw [← mul_pow, unit,one_pow]
  have r : (x^p-x)*(x^p-v)=0 := by linear_combination x^p*stable-e+unit
  rcases mul_eq_zero.mp r with t|t
  · left
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ (show x≠0 by intro h; simp [h] at unit)
    rw [← pow_succ,Nat.sub_add_cancel hp,one_mul]
    exact sub_eq_zero.mp t
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ',sub_eq_zero.mp t,unit]

end BitRace.Hidden

import RecoverBudget

/-! 半和与半差分支。只在局部域上选择方向。 -/
namespace BitRace.TwinTrace
open BitRace.Hidden BitRace.Recover
variable {K : Type*} [Field K]

theorem root [IsAlgClosed K] (t : K) (two : (2:K) ≠ 0) :
    ∃ x v : K, x*v=1 ∧ x+v=t := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (by decide : 0 < (2:ℕ))
  refine ⟨(t+b)/2,(t-b)/2,?_,?_⟩
  · field_simp
    linear_combination -hb
  · field_simp
    ring

theorem pair [IsAlgClosed K] (t : K) (two : (2:K) ≠ 0) (i j : ℕ) :
    D t (i+j+j)+D t i = D t (i+j)*D t j := by
  obtain ⟨x,v,u,rfl⟩ := root t two
  linear_combination -diff u i j

theorem zeroTrace {x v : K} (unit : x*v=1) (i : ℕ) :
    D (x+v) i=0 ↔ x^(2*i) = -1 := by
  have p : x^i*v^i=1 := by rw [← mul_pow,unit,one_pow]
  have nz : x^i ≠ 0 := by intro h; rw [h,zero_mul] at p; exact zero_ne_one p
  rw [traceD unit,mul_comm 2 i,pow_mul]
  constructor
  · intro h
    linear_combination x^i*h-p
  · intro h
    apply mul_left_cancel₀ nz
    linear_combination h+p

theorem branches {x v : K} (u : x*v=1) (i j : ℕ) :
    D (x+v) (i+j+j)+D (x+v) i=0 ↔
      x^(2*(i+j))= -1 ∨ x^(2*j)= -1 := by
  have eq := diff u i j
  rw [← eq,sub_add_cancel,mul_eq_zero,zeroTrace u,zeroTrace u]

theorem guard [IsAlgClosed K] (t : K) (two : (2:K) ≠ 0) (m : ℕ) (mp : 0 < m) :
    (D t m ^2-2)^2+t^2-4 = D t (2*m-1)*D t (2*m+1) := by
  obtain ⟨x,v,u,rfl⟩ := root t two
  have dup (a : ℕ) : D (x+v) (a+a) = D (x+v) a ^2-2 := by
    have e := diff u 0 a
    simp only [zero_add,D] at e
    rw [← e,sq]
  cases m with
  | zero => omega
  | succ m =>
    have d := diff u 2 (2*(m+1)-1)
    rw [show 2+(2*(m+1)-1)=2*(m+1)+1 by omega,
        show 2*(m+1)+1+(2*(m+1)-1)=(m+1+(m+1))+(m+1+(m+1)) by omega,
        dup,dup] at d
    rw [show D (x+v) 2=(x+v)^2-2 by simp [D,sq]] at d
    linear_combination -d

theorem peel {e k r : ℕ} (p : r.Prime) (d : e ∣ k*r) (miss : ¬e ∣ k) : r ∣ e := by
  obtain ⟨v,h⟩ := d
  rcases p.dvd_mul.mp (show r ∣ e*v by rw [← h]; exact dvd_mul_left _ _) with g|g
  · exact g
  obtain ⟨w,hw⟩ := g
  apply False.elim
  apply miss
  exact ⟨w,Nat.eq_of_mul_eq_mul_right p.pos (by rw [h,hw];ring)⟩

theorem force {x : K} {s C : ℕ} (odd : (-1:K) ≠ 1)
    (neg : (x^(2^s))^C= -1) :
    ∃ e : ℕ, e ∣ C ∧ orderOf x = 2^(s+1)*e := by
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
  exact ⟨e,⟨m,hC⟩,he⟩

end BitRace.TwinTrace

import RaceSumTower

/-! 模 p² 阶约束回降到 p。模七的负一不是平方，因而迹必须落回素域。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}
namespace Tower
variable {p j : ℕ} {K : Type} [Field K]

theorem lower (hp : 1<p) (s : 7^(j+1) ∣ p^2-1 ∨ 7^(j+1) ∣ p^2+1) :
    7^(j+1) ∣ p-1 ∨ 7^(j+1) ∣ p+1 := by
  rcases s with h|h
  · have e : p^2-1=(p-1)*(p+1) := by
      obtain ⟨q,e⟩ := Nat.exists_eq_add_of_le hp.le
      rw [e,show 1+q-1=q by omega,Nat.sub_eq_of_eq_add (by ring : (1+q)^2=q*(1+q+1)+1)]
    rw [e] at h
    by_cases dv : 7 ∣ p-1
    · left
      have cp : Nat.Coprime 7 (p+1) := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr (by omega)
      exact (cp.pow_left _).dvd_of_dvd_mul_right h
    · right
      exact (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr dv).pow_left _).dvd_of_dvd_mul_left h
  · have bad := (dvd_pow_self 7 (Nat.succ_ne_zero j)).trans h
    have r : ((p%7)^2+1)%7=0 := by
      rw [Nat.add_mod,Nat.pow_mod (p%7),Nat.mod_mod,←Nat.pow_mod,←Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd bad
    have hh := Nat.mod_lt p (by decide : 0<7)
    interval_cases p%7 <;> contradiction

theorem fixedSign {x y : K} {r : ℕ} (prod : x*y=1) (hr : 0<r)
    (sum : x^r+y^r=x+y) :
    orderOf x ∣ r-1 ∨ orderOf x ∣ r+1 := by
  have hv : x^r*y^r=1 := by rw [←mul_pow,prod,one_pow]
  have cases' : (x^r-x)*(x^r-y)=0 := by linear_combination x^r*sum - hv + prod
  rcases mul_eq_zero.mp cases' with e|e
  · left
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one prod)
    rw [←pow_succ,Nat.sub_add_cancel hr,one_mul]
    exact sub_eq_zero.mp e
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ,sub_eq_zero.mp e,mul_comm,prod]

theorem fixedSum {x y : K} (prod : x*y=1) (hp : 1<p)
    (s : orderOf x ∣ p-1 ∨ orderOf x ∣ p+1) : x^p+y^p=x+y := by
  have h (r : ℕ) (e : orderOf x ∣ r) : x^r=1 ∧ y^r=1 := by
    have eq := orderOf_dvd_iff_pow_eq_one.mp e
    exact ⟨eq,by simpa [eq] using (show x^r*y^r=1 by rw [←mul_pow,prod,one_pow])⟩
  rcases s with s|s
  · obtain ⟨a,b⟩ := h _ s
    conv_lhs => rw [←Nat.sub_add_cancel hp.le,pow_succ,pow_succ,a,b,one_mul,one_mul]
  · obtain ⟨a,b⟩ := h _ s
    rw [pow_succ] at a b
    have e : x^p=y := mul_right_cancel₀ (left_ne_zero_of_mul_eq_one prod) (a.trans (by rw [mul_comm,prod]))
    have f : y^p=x := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one prod) (b.trans prod.symm)
    rw [e,f,add_comm]
end Tower
end BitRace.OrbitEnd.Joint.SumGate

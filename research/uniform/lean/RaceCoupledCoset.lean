import RaceCoupledFactors

/-! 循环群指数坐标中的精确计数。 -/
namespace BitRace.Coupled
variable {K : Type} [Field K] {g : K} {s k m a : ℕ}

theorem character {N : ℕ} {u δ : K} (sq : δ^2=3) (ne : u^2-3≠0)
    (frob : (u-δ)^(2*N+1)=u+δ) :
    ((u+δ)/(u-δ))^(N+1)=(u^2-3)^N := by
  have norm : (u+δ)*(u-δ)=u^2-3 := by linear_combination -sq
  have nz := (mul_ne_zero_iff.mp (by rw [norm];exact ne : (u+δ)*(u-δ)≠0)).2
  rw [←norm,div_pow,div_eq_iff (pow_ne_zero _ nz),mul_pow,mul_assoc,←pow_add,
    show N+(N+1)=2*N+1 by omega]
  rw [frob,pow_succ]

theorem projected (ord : orderOf g = m*level s k) (hm : 0 < m)
    (ha : Odd a) (i : ℕ) :
    orderOf ((g^a*(g^i)^2)^m)=level s k ↔ ¬7 ∣ a+2*i := by
  have h : orderOf (g^m)=level s k := by
    rw [orderOf_pow_of_dvd hm.ne' (show m ∣ orderOf g by rw [ord];exact dvd_mul_right ..),
      ord,Nat.mul_div_cancel_left _ hm]
  have eq : (g^a*(g^i)^2)^m=(g^m)^(a+2*i) := by
    rw [←pow_mul,←pow_add,←pow_mul,←pow_mul];ring_nf
  have odd : Odd (a+2*i) := by obtain ⟨t,ht⟩ := ha;exact ⟨t+i,by omega⟩
  have nz : a+2*i≠0 := by rw [Nat.odd_iff] at odd;omega
  rw [eq,orderOf_pow' _ nz,h]
  have cp : (level s k).Coprime (a+2*i) ↔ ¬7 ∣ a+2*i := by
    rw [Nat.coprime_comm,level,Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (by omega),
      Nat.coprime_pow_right_iff (by omega),Nat.coprime_two_right,and_iff_right odd,
      Nat.coprime_comm,(by decide : Nat.Prime 7).coprime_iff_not_dvd]
  rw [←cp,Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro e
    have z := Nat.div_mul_cancel (Nat.gcd_dvd_left (level s k) (a+2*i))
    rw [e] at z
    exact Nat.eq_of_mul_eq_mul_left (by unfold level;positivity : 0<level s k)
      (z.trans (mul_one _).symm)
  · intro e;rw [e,Nat.div_one]

def win (a i : ℕ) : ℕ := if 7 ∣ a+2*i then 0 else 1

theorem block (a n : ℕ) : ∑ i ∈ Finset.range (7*n), win a i = 6*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Nat.mul_succ 6]
    congr 1
    have e (j : ℕ) : win a (7*n+j)=win (a%7) j := by
      unfold win;simp only [show (7 ∣ a+2*(7*n+j)) ↔ 7 ∣ a%7+2*j by omega]
    simp only [e]
    have h := Nat.mod_lt a (by decide : 0<7)
    interval_cases a%7 <;> decide +kernel

theorem six (ord : orderOf g=m*level s k) (hm : 0 < m) (ha : Odd a) :
    7 * ∑ i ∈ Finset.range (m*level s k),
      (if orderOf ((g^a*(g^i)^2)^m)=level s k then 1 else 0 : ℕ) = 6*(m*level s k) := by
  simp only [projected ord hm ha,ite_not]
  change 7 * ∑ i ∈ Finset.range (m*level s k), win a i = _
  obtain ⟨n,h⟩ : 7 ∣ m*level s k :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self 7 (Nat.succ_ne_zero k)) _) _
  rw [h,block];ring

end BitRace.Coupled

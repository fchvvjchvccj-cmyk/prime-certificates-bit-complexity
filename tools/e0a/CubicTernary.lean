import CubicLocal

/-! 非零方向保留完整的三进赋值。 -/
namespace BitRace.CubicGate.Actual.Parts
variable {n r i E j : ℕ}

theorem six [Fact r.Prime] (dv : r ∣ phi n) (two : 2<r) (three : r≠3)
    (dir : i=1 ∨ i=2) : orderOf (-(n:ZMod r)^i)=6 := by
  have o : (n : ZMod r)≠1 := by
    intro e
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    unfold phi at h
    push_cast at h
    rw [e] at h
    apply three
    apply (Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime) (by decide : Nat.Prime 3)).mp
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination h
  have t := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (cube dv)
  push_cast at t
  have e : orderOf (n:ZMod r)=3 := orderOf_eq_prime t o
  let x := -(n:ZMod r)^i
  have sqr : orderOf (x^2)=3 := by
    unfold x
    rw [neg_sq, ← pow_mul,orderOf_pow' _ (by omega : i*2≠0),e]
    rcases dir with rfl|rfl <;> decide
  have third : x^3= -1 := by
    unfold x
    rw [show (-(n:ZMod r)^i)^3= -(((n:ZMod r)^i)^3) by ring,← pow_mul,mul_comm,pow_mul,t,one_pow]
  have top : x^6=1 := by rw [show 6=3*2 by decide,pow_mul,third]; ring
  have no : ¬ orderOf x ∣ 3 := by
    intro h
    have bad := orderOf_dvd_iff_pow_eq_one.mp h
    rw [third] at bad
    apply Nat.not_dvd_of_pos_of_lt (by decide : 0<2) two
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination -bad
  have h := orderOf_dvd_of_pow_eq_one top
  have g : 3 ∣ orderOf x := by
    rw [← sqr]
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
  have l := Nat.le_of_dvd (by decide : 0<6) h
  have p := Nat.pos_of_dvd_of_pos h (by decide : 0<6)
  change orderOf x=6
  have ne3 : orderOf x≠3 := fun eq => no (eq ▸ dvd_refl _)
  omega

theorem boost {a : ZMod r} [Fact r.Prime] (dv : r ∣ phi n) (two : 2<r) (three : r≠3)
    (dir : i=1 ∨ i=2) (ep : E≠0) (odd : ¬ 2 ∣ E)
    (h : a^(E*2^j)= -(n:ZMod r)^i) :
    (orderOf a).factorization 2=j+1 ∧
    (orderOf a).factorization 3=E.factorization 3+1 ∧
    2^(j+1)*3^(E.factorization 3+1) ∣ r-1 := by
  have ne : E*2^j≠0 := by positivity
  have e := six dv two three dir
  rw [← h,orderOf_pow' _ ne] at e
  have az : a≠0 := by
    intro z
    have b : 0<(orderOf a) := by
      by_contra! bad
      rw [show orderOf a=0 by omega,Nat.zero_div] at e
      contradiction
    simp [z] at b
  have rt := ZMod.orderOf_dvd_card_sub_one az
  have nz := (Nat.pos_of_dvd_of_pos rt (by omega : 0<r-1)).ne'
  have val (q : ℕ) :
      (orderOf a).factorization q - (E*2^j).factorization q = (6:ℕ).factorization q := by
    have g := congrArg (fun d : ℕ => d.factorization q) e
    simp only [Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd nz ne,
      Finsupp.tsub_apply,Finsupp.inf_apply] at g
    omega
  have l := val 2
  have k := val 3
  have c2 : (6:ℕ).factorization 2=1 := by decide +kernel
  have c3 : (6:ℕ).factorization 3=1 := by decide +kernel
  simp only [Nat.factorization_mul ep (by positivity : 2^j≠0),Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd odd,
    Nat.prime_two.factorization_self,c2,c3,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)] at l k
  have h2 : (orderOf a).factorization 2=j+1 := by omega
  have h3 : (orderOf a).factorization 3=E.factorization 3+1 := by omega
  refine ⟨h2,h3,dvd_trans ?_ rt⟩
  rw [← h2, ← h3]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
  · exact (Nat.Coprime.pow_left _ ((show Nat.Coprime 2 3 by decide).pow_right _))
  · exact Nat.ordProj_dvd _ _
  exact Nat.ordProj_dvd _ _

end BitRace.CubicGate.Actual.Parts

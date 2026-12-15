import Mathlib

/-! 位长为 2rt+1 的全一输入。对任意奇数 r≥5 分离旧素因子和新素因子。 -/
namespace BitRace.OddBound

variable {X r t q k : ℕ}

def num (r t : ℕ) := 2^(2*r*t+1)-1

theorem large (hr : 5≤r) (hx : 4≤X) : r*X^2 ≤ X^(r-1) := by
  induction r,hr using Nat.le_induction with
  | base =>
    change 5*X^2 ≤ X^4
    nlinarith [Nat.mul_le_mul_right (X^2) (show 5≤X^2 by nlinarith)]
  | succ r h ih =>
    rw [show r+1-1=r-1+1 by omega,pow_succ]
    exact (show (r+1)*X^2 ≤ r*X^2*X by
      rw [mul_right_comm r]
      exact Nat.mul_le_mul_right _ (by nlinarith)).trans (Nat.mul_le_mul_right _ ih)

theorem old (hx : 4≤X) (hr : 5≤r) (hq : q.Prime) (odd : Odd q)
    (d : q ∣ X^2-1) (dv : q^k ∣ (X^2)^r-1) : q^k ≤ X^(r-1) := by
  let : Fact q.Prime := ⟨hq⟩
  have lo : 1<X^2 := by nlinarith
  have hi := one_lt_pow₀ lo (show r≠0 by omega)
  have nz : ¬q ∣ X^2 := by
    intro u
    have a := Nat.dvd_sub u d
    rw [show X^2-(X^2-1)=1 by omega] at a
    exact hq.not_dvd_one a
  have e := Nat.multiplicity_pow_sub_pow odd lo d nz (by omega : r≠0)
  rw [one_pow] at e
  have le := (Nat.factorization_le_iff_dvd (pow_ne_zero k hq.ne_zero)
    (by omega)).mpr dv q
  rw [Nat.factorization_pow_self hq,Nat.factorization_def _ hq,e,
    ←Nat.factorization_def _ hq,←Nat.factorization_def _ hq] at le
  have b := Nat.pow_le_pow_right hq.pos le
  rw [pow_add,mul_comm] at b
  exact (b.trans (Nat.mul_le_mul (Nat.ordProj_le _ (by omega))
    ((Nat.ordProj_le _ (by omega : X^2-1≠0)).trans (Nat.sub_le _ _)))).trans (large hr hx)

theorem fresh (hx : 4≤X) (hr : 5≤r) (o : Odd r) (hq : q.Prime) (odd : Odd q)
    (no : ¬q ∣ X^2-1) (dv : q^k ∣ (X^2)^r-1) : q^k < 2*X^(r-1) := by
  have lo : 1<X^r := one_lt_pow₀ (by omega) (by omega)
  have eq (x : ℕ) (h : 1<x) : x^2-1=(x-1)*(x+1) := by
    apply Nat.sub_eq_of_eq_add
    nlinarith [congrArg (fun z => z*(x+1)) (Nat.sub_add_cancel h.le)]
  rw [←pow_mul,mul_comm 2,pow_mul,eq _ lo] at dv
  rw [eq _ (by omega)] at no
  have avoid : ¬q ∣ X^r-1 ∨ ¬q ∣ X^r+1 := by
    by_contra! h
    have z := Nat.dvd_sub h.2 h.1
    rw [show X^r+1-(X^r-1)=2 by omega] at z
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp z
    have := Nat.odd_iff.mp odd
    omega
  have cut : (X-1)*q^k ≤ X^r+1 := by
    rcases avoid with l|u
    · have cap := ((hq.coprime_iff_not_dvd.mpr l).pow_left k).dvd_of_dvd_mul_left dv
      have sub : X+1 ∣ X^r+1 := by
        have z := o.add_dvd_pow_add_pow (X:ℤ) 1
        rw [one_pow] at z
        exact_mod_cast z
      have a := hq.coprime_iff_not_dvd.mpr (fun d => no (dvd_mul_of_dvd_right d _))
      exact (Nat.mul_le_mul_right _ (by omega : X-1≤X+1)).trans
        (Nat.le_of_dvd (by omega) ((a.pow_left k).symm.mul_dvd_of_dvd_of_dvd sub cap))
    · have cap := ((hq.coprime_iff_not_dvd.mpr u).pow_left k).dvd_of_dvd_mul_right dv
      have sub : X-1 ∣ X^r-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one X (one_dvd r)
      have a := hq.coprime_iff_not_dvd.mpr (fun d => no (dvd_mul_of_dvd_left d _))
      exact (Nat.le_of_dvd (by omega : 0<X^r-1)
        ((a.pow_left k).symm.mul_dvd_of_dvd_of_dvd sub cap)).trans (by omega)
  have up : 1<X^(r-1) := one_lt_pow₀ (by omega) (by omega)
  have e : X^r=X^(r-1)*X := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  apply Nat.lt_of_mul_lt_mul_left (a:=X-1)
  nlinarith [congrArg (fun z => z*X^(r-1)) (Nat.sub_add_cancel (by omega : 1≤X))]

theorem cap (ht : 2≤t) (hr : 5≤r) (o : Odd r) (hq : q.Prime)
    (dv : q^k ∣ num r t-1) : q^k < 2^(t*(r-1)+1) := by
  let X := 2^t
  have hx : 4≤X := Nat.pow_le_pow_right (by decide : 0<2) ht
  have ev : 2 ∣ X := dvd_pow_self _ (by omega)
  have lo : 1<X^2 := by nlinarith
  have hi := one_lt_pow₀ lo (show r≠0 by omega)
  have eq : num r t-1=2*((X^2)^r-1) := by
    rw [num,pow_succ,show 2*r*t=t*2*r by ring,pow_mul,pow_mul]
    unfold X at *
    omega
  rw [eq] at dv
  rw [pow_succ',pow_mul]
  change q^k < 2*X^(r-1)
  have up : 1<X^(r-1) := one_lt_pow₀ (by omega) (by omega)
  rcases hq.eq_two_or_odd with e|odd
  · subst q
    have ev' : 2 ∣ (X^2)^r :=
      dvd_trans (dvd_trans ev (dvd_pow_self _ (by decide : (2:ℕ)≠0))) (dvd_pow_self _ (by omega))
    have u := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ (X^2)^r-1)
    have := Nat.le_of_dvd (by decide : 0<2) ((u.pow_left k).dvd_of_dvd_mul_right dv)
    omega
  have odd := Nat.odd_iff.mpr odd
  have e : ¬q ∣ 2 := by
    intro d
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d
    have := Nat.odd_iff.mp odd
    omega
  have d := ((hq.coprime_iff_not_dvd.mpr e).pow_left k).dvd_of_dvd_mul_left dv
  by_cases a : q ∣ X^2-1
  · exact (old hx hr hq odd a d).trans_lt (by omega)
  exact fresh hx hr o hq odd a d

end BitRace.OddBound

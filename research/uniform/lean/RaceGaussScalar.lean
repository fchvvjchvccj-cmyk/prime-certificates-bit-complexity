import RaceGaussFrob

/-! 七进指数恰为一时，利用判别式负七，只算基环的一条迹。 -/
namespace BitRace.Gauss
open Coupled
variable {K : Type} [Field K] {x y : K} {q t s : ℕ}

theorem scalar (two : (2:K)≠0) (inv : x*y=1)
    (pass : powerSum (x+y) 1 (t*2^s)=0) :
    orderOf (x^t)=2^(s+2) := by
  rw [explicit rfl (by rw [inv,one_pow])] at pass
  let d := t*2^s
  have p : x^d*y^d=1 := by rw [←mul_pow,inv,one_pow]
  have f : (x^t)^(2^(s+1))= -1 := by
    rw [pow_succ,pow_mul (x^t),←pow_mul x]
    change (x^d)^2= -1
    change x^d+y^d=0 at pass
    linear_combination x^d*pass-p
  have r : orderOf ((x^t)^(2^(s+1)))=2 := by
    rw [f]
    exact orderOf_eq_prime (by ring) (by intro h;apply two;linear_combination -h)
  rw [restore (by positivity) (fun _ hp h => hp.dvd_of_dvd_pow h)] at r
  exact r.trans (pow_succ (2:ℕ) (s+1)).symm

theorem easy (two : (2:K)≠0) (inv : x*y=1)
    (pass : powerSum (x+y) 1 (t*2^s)=0) (gt : 1<q)
    (dir : (x^(q-1)=1 ∧ 7 ∣ q^3-1) ∨ (x^(q+1)=1 ∧ 7 ∣ q^3+1)) :
    2^(s+2)*7 ∣ q^3-1 ∨ 2^(s+2)*7 ∣ q^3+1 := by
  have h := scalar two inv pass
  have cp := (by decide : Nat.Coprime 2 7).pow_left (s+2)
  have g (i : ℕ) (f : x^i=1) : 2^(s+2) ∣ i := by
    rw [←h];apply orderOf_dvd_of_pow_eq_one
    rw [pow_right_comm,f,one_pow]
  rcases dir with ⟨e,u⟩|⟨e,u⟩
  · left;apply cp.mul_dvd_of_dvd_of_dvd _ u
    have a := ((Nat.modEq_iff_dvd' gt.le).mpr (g _ e)).pow 3
    rw [one_pow] at a
    exact (Nat.modEq_iff_dvd' (by have := gt.le;exact Nat.one_le_iff_ne_zero.mpr (by positivity))).mp a
  · right;apply cp.mul_dvd_of_dvd_of_dvd _ u
    have a := Int.ofNat_dvd.mpr (g _ e)
    push_cast at a
    rw [←Int.ofNat_dvd];push_cast
    rw [show (q:ℤ)^3+1=(q+1)*((q:ℤ)^2-q+1) by ring]
    exact dvd_mul_of_dvd_left a _

theorem sufficient (inv : x*y=1) (p : x^(2*t)= -1) :
    powerSum (x+y) 1 t=0 := by
  rw [explicit rfl (by rw [inv,one_pow])]
  apply mul_left_cancel₀ (pow_ne_zero t (left_ne_zero_of_mul_eq_one inv))
  rw [mul_add,←sq,←mul_pow,inv,one_pow,mul_zero,←pow_mul,mul_comm t,p,neg_add_cancel]

end BitRace.Gauss

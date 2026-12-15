import SpOrbit
namespace BitRace.Sp

/-- 任意一对前缀可用较大前缀的统一下界。 -/
theorem pair {R : Type*} [Group R] (x : R) {J e f : ℕ} (o : orderOf x=J)
    (h : f<e) :
    J≤orderOf (x^e/x^f)*e := by
  rw [div_eq_mul_inv,←pow_sub x h.le]
  have a : 0<e-f := by omega
  have u : J≤orderOf (x^(e-f))*(e-f) := by
    rw [orderOf_pow' x a.ne',o]
    have t := Nat.gcd_dvd_left J (e-f)
    exact le_trans (Nat.div_mul_cancel t).ge (Nat.mul_le_mul_left _ (Nat.le_of_dvd a (Nat.gcd_dvd_right J _)))
  exact u.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem auto {R : Type*} [Monoid R] (x : R) (a : R ≃* R) {p : ℕ} (hp : p.Prime)
    (d : p ∣ orderOf x) (nz : orderOf x≠0) (eq : a x=x^p) : False := by
  have b : orderOf (a x)=orderOf x := by
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one (by rw [←map_pow,pow_orderOf_eq_one,map_one])
    · exact orderOf_dvd_of_pow_eq_one (a.injective (by rw [map_pow,map_one,pow_orderOf_eq_one]))
  rw [eq,orderOf_pow' _ hp.ne_zero,Nat.gcd_eq_right d] at b
  exact (Nat.div_lt_self (by omega : 0<orderOf x) hp.one_lt).ne b

theorem lifted {R : Type*} [Monoid R] (x : R) {a b e : ℕ} (y : x^a=x^b)
    (lt : a<b) (u : e ∣ orderOf x) (unit : IsUnit x) : e ∣ b-a := by
  apply u.trans
  apply orderOf_dvd_of_pow_eq_one
  apply (unit.pow a).mul_left_cancel
  rw [←pow_add,Nat.add_sub_of_le lt.le,mul_one,y]

end BitRace.Sp

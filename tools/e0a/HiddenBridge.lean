import HiddenOrder

/-! 将两个局部域的结论接到一个方向的确定性排除。 -/
namespace BitRace.Hidden
open BitRace.CubicGate.Actual

theorem ternary {r h : ℕ} (pr : r.Prime) (nz : (3 : ZMod r) ≠ 0)
    (z : ZMod r) (a : (z^(3^h))^2 + z^(3^h)+1=0) :
    orderOf z = 3^(h+1) ∧ 3^(h+1) ∣ r-1 := by
  have : Fact r.Prime := ⟨pr⟩
  have notone : z^(3^h) ≠ 1 := by
    intro he
    rw [he] at a
    exact nz (by linear_combination a)
  have hi : z^(3^(h+1)*1)=1 := by
    rw [mul_one,pow_succ,pow_mul]
    linear_combination (z^(3^h)-1)*a
  have hd := orderOf_dvd_of_pow_eq_one hi
  have lo : 3^(h+1) ∣ orderOf z := by
    apply force hd
    intro l pl lf small
    have el := (Nat.prime_dvd_prime_iff_eq pl Nat.prime_three).mp (pl.dvd_of_dvd_pow lf)
    have e := orderOf_dvd_iff_pow_eq_one.mp small
    rw [el,mul_one,pow_succ,Nat.mul_div_cancel _ (by decide : 0<3)] at e
    exact notone e
  rw [mul_one] at hd
  have zz : z ≠ 0 := by intro e; rw [e,zero_pow (by positivity)] at hi; exact zero_ne_one hi
  exact ⟨Nat.dvd_antisymm hd lo,dvd_trans lo (ZMod.orderOf_dvd_card_sub_one zz)⟩

theorem complementary {n p q m : ℕ} (eq : n=p*q) (hp : 1<p) (hq : 1<q)
    (d : m ∣ n+1) (pair : m ∣ p-1 ∨ m ∣ p+1) :
    ∃ x : ℕ, 1<x ∧ x<n ∧ x ∣ n ∧ x ≡ 1 [MOD m] := by
  rcases pair with pos | neg
  · exact ⟨p,hp,by nlinarith,⟨q,eq⟩,
      ((Nat.modEq_iff_dvd' hp.le).mpr pos).symm⟩
  have hh := Nat.dvd_sub (dvd_mul_of_dvd_left neg q) (show m ∣ n+1 from d)
  rw [eq,add_mul,one_mul,show p*q+q-(p*q+1)=q-1 by omega] at hh
  exact ⟨q,hq,by nlinarith,⟨p,eq.trans (mul_comm _ _)⟩,
    ((Nat.modEq_iff_dvd' hq.le).mpr hh).symm⟩

theorem finish {n F C : ℕ} (pos : 1<n) (split : n+1=F*C)
    (rough : ∀ r : ℕ, r.Prime → r ∣ C → C^3 < r^10)
    (loc : ∀ p : ℕ, p.Prime → p ∣ n → ∃ e : ℕ,
      1<e ∧ e ∣ C ∧ (F*e ∣ p-1 ∨ F*e ∣ p+1))
    (screen : ∀ x : ℕ, 1<x → x<n → x ∣ n →
      ∀ e : ℕ, e ∣ C → C^3 < e^10 → ¬ x ≡ 1 [MOD F*e]) : n.Prime := by
  let p := n.minFac
  have pr : p.Prime := Nat.minFac_prime (by omega)
  have dv : p ∣ n := Nat.minFac_dvd n
  obtain ⟨e,gt,ec,signs⟩ := loc p pr dv
  obtain ⟨r,rp,re⟩ := Nat.exists_prime_and_dvd (by omega : e ≠ 1)
  have mass := (rough r rp (dvd_trans re ec)).trans_le
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega : 0 < e) re) 10)
  obtain ⟨q,eq⟩ := dv
  by_cases one : q=1
  · rwa [eq,one,mul_one]
  have pq : 1<q := by
    have z : q ≠ 0 := by intro h; rw [h,mul_zero] at eq; omega
    omega
  have m : F*e ∣ n+1 := split ▸ Nat.mul_dvd_mul_left F ec
  obtain ⟨x,g,l,d,a⟩ := complementary eq pr.one_lt pq m signs
  exact (screen x g l d e ec mass a).elim

end BitRace.Hidden

import BitRace.Replay.TowerClock
import RacePlusTrace

/-! 两条整数递推产生随层数增长的辅助模数。等号只交付局部余类结论。 -/

namespace BitRace.Tower
open PlusTrace

variable {x s n p : ℕ}

theorem power_value (x s : ℕ) : term 0 x s = x^(2^s) := by
  induction s with
  | zero => simp [term]
  | succ s ih => rw [last,grow,ih,add_zero,pow_succ,pow_mul,sq]

theorem one_side (hx : Even x) (eq : n=term 0 x s+1) :
    2^(s+1) ∣ n-1 ∧ ∀ p : ℕ, p.Prime → p ∣ n → 2^(s+1) ∣ p-1 := by
  rw [power_value] at eq
  have dv : 2^(s+1) ∣ n-1 := by
    rw [eq,Nat.add_sub_cancel]
    exact dvd_trans (pow_dvd_pow 2 (Nat.lt_two_pow_self (n:=s))) (pow_dvd_pow_of_dvd hx.two_dvd _)
  refine ⟨dv,?_⟩
  intro p hp hn
  have hn2 : 2 ∣ n-1 := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero s)) dv
  have hn1 : 1≤n := by omega
  have hi : 2<p := by
    rcases hp.eq_two_or_odd with a|a
    · subst p;omega
    have := hp.two_le
    omega
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod p) (n:=2),Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hi
  have e := (ZMod.natCast_eq_zero_iff n p).mpr hn
  rw [eq,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at e
  have neg := eq_neg_of_add_eq_zero_left e
  have nz : (x:ZMod p) ≠ 0 := by
    intro z
    rw [z,zero_pow (by positivity)] at e
    simp at e
  apply dyadic (x:=(x:ZMod p)) (u:=1) h2 _ (ZMod.pow_card_sub_one_eq_one nz)
  rwa [mul_one]

theorem double {A : Type} [CommRing A] (a : A) (s : ℕ) :
    (pair a (2^(s+1))).1 = (pair a (2^s)).1 ^ 2 - 2 := by
  rw [pow_succ',pair]
  simp [show 2*2^s≠0 by positivity]

theorem trace_value (n x s : ℕ) :
    (pair (↑(x+2:ℕ):ZMod n) (2^s)).1 = ↑(term 4 x s+2:ℕ) := by
  induction s with
  | zero =>
    change (pair (↑(x+2:ℕ):ZMod n) 1).1 = _
    rw [pair]
    simp [term,pair]
    ring
  | succ s ih =>
    rw [double,ih,last,grow]
    push_cast
    ring

theorem odd_trace (hx : Odd x) (s : ℕ) : Odd (term 4 x s) := by
  induction s with
  | zero => exact hx
  | succ s ih =>
    rw [last,grow]
    exact ih.mul (ih.add_even (by decide))

theorem lifted (hx : Odd x) (pos : 0<s) : 2^(s+2) ∣ term 4 x s+3 := by
  induction s,pos using Nat.le_induction with
  | base =>
    change 8 ∣ x*(x+4)+3
    rw [show x*(x+4)+3=(x+1)*(x+3) by ring]
    have := Nat.odd_iff.mp hx
    rcases (show x%4=1 ∨ x%4=3 by omega) with h|h
    · exact Nat.mul_dvd_mul (by omega : 2 ∣ x+1) (by omega : 4 ∣ x+3)
    · exact Nat.mul_dvd_mul (by omega : 4 ∣ x+1) (by omega : 2 ∣ x+3)
  | succ s _ ih =>
    have h := Nat.odd_iff.mp (odd_trace hx s)
    rw [last,grow,show s+1+2=s+2+1 by omega,pow_succ,
      show term 4 x s*(term 4 x s+4)+3=(term 4 x s+3)*(term 4 x s+1) by ring]
    exact Nat.mul_dvd_mul ih (by omega)

theorem two_side (hx : Odd x) (pos : 0<s) (eq : n=term 4 x s+2) :
    2^(s+2) ∣ n+1 ∧ ∀ p : ℕ, p.Prime → p ∣ n → 2^(s+2) ∣ p-1 ∨ 2^(s+2) ∣ p+1 := by
  refine ⟨by rw [eq];exact lifted hx pos,?_⟩
  intro p hp dv
  have hi : 2<p := by
    have o := Nat.odd_iff.mp (odd_trace hx s)
    rcases hp.eq_two_or_odd with h|h
    · subst p;omega
    have := hp.two_le
    omega
  apply forces (a:=x+2) (u:=1) hp hi dv
  rw [Gate,mul_one,trace_value,← eq,ZMod.natCast_self]

end BitRace.Tower

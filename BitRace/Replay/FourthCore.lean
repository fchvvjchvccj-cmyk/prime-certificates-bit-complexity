import BitRace.GapRace
import BitRace.EF.Criterion.SmoothRatio

/-! A fourth-root local order is sufficient beside a large order
modulo the whole input. Repeated factors are allowed. -/
namespace BitRace.ShortSeeds.Fourth

variable {n x p q m F L : ℕ}

def Common (n F : ℕ) := ∀ r : ℕ, r.Prime → r ∣ n → F ∣ r-1

theorem transfer (hn : 2 ≤ n) (eq : x^(n-1) ≡ 1 [MOD n])
    (all : ∀ r : ℕ, r.Prime → r ∣ n → x^L ≡ 1 [MOD r]) :
    orderOf (x:ZMod n) ∣ L := by
  rw [orderOf_dvd_iff_pow_eq_one,EF.Criterion.power_one_iff]
  apply EF.Criterion.Smooth.lift_one hn _ all
  rw [pow_right_comm]
  simpa only [one_pow] using eq.pow L

theorem triple (hn : 2 ≤ n) (eq : x^(n-1) ≡ 1 [MOD n])
    (large : n < orderOf (x:ZMod n)^2) (cover : Common n F) (size : n ≤ F^4)
    (pp : p.Prime) (qp : q.Prime) (hm : 1 < m) (rep : n = p*(q*m)) : False := by
  have a := cover p pp ⟨q*m,rep⟩
  have b := cover q qp ⟨p*m,by rw [rep];ring⟩
  have md : m ∣ n := ⟨p*q,by rw [rep];ring⟩
  have c : F ∣ m.totient := by
    obtain ⟨v,prime,dv⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have h := Nat.totient_dvd_of_dvd dv
    rw [Nat.totient_prime prime] at h
    exact (cover v prime (dv.trans md)).trans h
  obtain ⟨A,ea⟩ := a
  obtain ⟨B,eb⟩ := b
  obtain ⟨C,ec⟩ := c
  let L := F*A*B*C
  have exact_prod : L*F^2 = (p-1)*(q-1)*m.totient := by
    rw [ea,eb,ec]
    unfold L
    ring
  have pos : 0 < L := by
    have h : 0 < (p-1)*(q-1)*m.totient :=
      Nat.mul_pos (Nat.mul_pos (by have := pp.one_lt;omega) (by have := qp.one_lt;omega))
        (Nat.totient_pos.mpr (by omega))
    rw [← exact_prod] at h
    exact Nat.pos_of_mul_pos_right h
  have cheap : L*F^2 < n := by
    rw [exact_prod,rep,← mul_assoc p q m]
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      (Nat.totient_lt _ hm) (Nat.mul_pos pp.pos qp.pos)
  have power : ∀ r : ℕ, r.Prime → r ∣ n → r-1 ∣ L := by
    intro r pr dv
    rw [rep,pr.dvd_mul,pr.dvd_mul] at dv
    rcases dv with l|l|l
    · have same := ((Nat.dvd_prime pp).mp l).resolve_left pr.ne_one
      rw [same,ea]
      exact ⟨B*C,by unfold L;ring⟩
    · have same := ((Nat.dvd_prime qp).mp l).resolve_left pr.ne_one
      rw [same,eb]
      exact ⟨A*C,by unfold L;ring⟩
    · have h := Nat.totient_dvd_of_dvd l
      rw [Nat.totient_prime pr,ec] at h
      exact h.trans ⟨A*B,by unfold L;ring⟩
  have bound : orderOf (x:ZMod n) ≤ L := by
    apply Nat.le_of_dvd pos
    apply transfer hn eq
    intro r pr dv
    let : Fact r.Prime := ⟨pr⟩
    have nz : (x : ZMod r) ≠ 0 := by
      have e := EF.Criterion.power_one_iff.mpr (eq.of_dvd dv)
      intro zero
      rw [zero,zero_pow (by omega : n-1 ≠ 0)] at e
      exact zero_ne_one e
    apply EF.Criterion.power_one_iff.mp
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)).trans (power r pr dv))
  have lower := large.trans_le (Nat.pow_le_pow_left bound 2)
  have higher : L^2 < n := by
    apply Nat.lt_of_mul_lt_mul_right (a := F^4)
    calc
      _ = (L*F^2)^2 := by ring
      _ < n^2 := Nat.pow_lt_pow_left cheap (by decide)
      _ ≤ n*F^4 := by rw [sq];exact Nat.mul_le_mul_left _ size
  exact lower.not_ge higher.le

end BitRace.ShortSeeds.Fourth

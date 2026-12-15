import BitRace.Replay.FourthCore

/-! The global order condition already excludes all products of two
primes, including their squares. -/
namespace BitRace.ShortSeeds.Fourth
open EF.Criterion

variable {n x p q m F : ℕ}

theorem double (hn : 2 ≤ n) (eq : x^(n-1) ≡ 1 [MOD n])
    (large : n < orderOf (x:ZMod n)^2) (pp : p.Prime) (qp : q.Prime)
    (le : p ≤ q) (rep : n = p*q) : False := by
  have pos : 0 < p-1 := by have := pp.one_lt;omega
  have bound : orderOf (x:ZMod n) ≤ p-1 := by
    apply Nat.le_of_dvd pos
    apply transfer hn eq
    intro r pr dv
    let : Fact r.Prime := ⟨pr⟩
    have h := power_one_iff.mpr (eq.of_dvd dv)
    have nz : (x : ZMod r) ≠ 0 := by
      intro zero
      rw [zero,zero_pow (by omega : n-1 ≠ 0)] at h
      exact zero_ne_one h
    apply power_one_iff.mp
    have fr := ZMod.pow_card_sub_one_eq_one nz
    rw [rep,pr.dvd_mul] at dv
    rcases dv with hl|hr
    · rwa [← ((Nat.dvd_prime pp).mp hl).resolve_left pr.ne_one]
    · have same := ((Nat.dvd_prime qp).mp hr).resolve_left pr.ne_one
      have e : n-1 = (r-1)*p+(p-1) := by
        rw [rep,same,Nat.sub_mul,one_mul,mul_comm q p]
        have := Nat.le_mul_of_pos_right p qp.pos
        omega
      rwa [e,pow_add,pow_mul,fr,one_pow,one_mul] at h
  have sq : (p-1)^2 ≤ n := by
    rw [rep,pow_two]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.sub_le _ _).trans le)
  exact large.not_ge ((Nat.pow_le_pow_left bound _).trans sq)

theorem criterion (hn : 2 ≤ n) (eq : x^(n-1) ≡ 1 [MOD n])
    (large : n < orderOf (x:ZMod n)^2) (cover : Common n F) (size : n ≤ F^4) :
    n.Prime := by
  by_contra bad
  let p := n.minFac
  have pp : p.Prime := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨u,e⟩ := Nat.minFac_dvd n
  change n = p*u at e
  have du : u ∣ n := ⟨p,e.trans (mul_comm _ _)⟩
  have hu : 1 < u := by
    have := Nat.pos_of_dvd_of_pos du (by omega : 0 < n)
    by_contra! no
    rw [show u = 1 by omega,mul_one] at e
    apply bad
    rwa [e]
  by_cases prime : u.Prime
  · exact double hn eq large pp prime (Nat.minFac_le_of_dvd hu du) e
  obtain ⟨q,qp,m,em⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  have hm : 1 < m := by
    by_contra! le
    interval_cases m
    · rw [mul_zero] at em;omega
    · rw [mul_one] at em
      apply prime
      rwa [em]
  exact triple hn eq large cover size pp qp hm (e.trans (congrArg (p*·) em))

end BitRace.ShortSeeds.Fourth

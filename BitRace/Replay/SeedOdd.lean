import BitRace.OffsetRace

/-! If every proper divisor has a cyclic unit group of order
dividing n-1, the only composite case left is a prime square. -/
namespace BitRace.ShortSeeds

variable {n m p q : ℕ}

theorem divisor_prime (hn : 1 < n) (odd : Odd n) (dv : m ∣ n) (gt : 1 < m)
    (cyc : IsCyclic (ZMod m)ˣ) (d : m.totient ∣ n-1) : m.Prime := by
  have ho := Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr odd).of_dvd_left dv)
  obtain ⟨p,l,pr,_,eq⟩ := (ZMod.isCyclic_units_iff_of_odd ho).mp cyc
  have cop : n.Coprime (n-1) := (Nat.coprime_self_sub_right hn.le).mpr (by simp)
  match l with
  | 0 => simp [eq] at gt
  | 1 => simpa [eq] using pr
  | t+2 =>
    have pm : p ∣ m := by rw [eq];exact dvd_pow_self p (by omega)
    have pd : p ∣ m.totient := by
      rw [eq,Nat.totient_prime_pow_succ pr]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    exact (pr.coprime_iff_not_dvd.mp (cop.of_dvd_left (pm.trans dv)) (pd.trans d)).elim

theorem recognize (hn : 1 < n) (odd : Odd n) (ns : n.sqrt^2 ≠ n)
    (proper : ∀ m : ℕ, 1 < m → m < n → m ∣ n →
      IsCyclic (ZMod m)ˣ ∧ m.totient ∣ n-1) : n.Prime := by
  by_contra bad
  let p := n.minFac
  have pp : p.Prime := Nat.minFac_prime (show n ≠ 1 by omega)
  have hp := pp.one_lt
  obtain ⟨q,eq⟩ := Nat.minFac_dvd n
  change n = p*q at eq
  have qd : q ∣ n := ⟨p,eq.trans (mul_comm _ _)⟩
  have hq : 1 < q := by
    have := Nat.pos_of_dvd_of_pos qd (by omega : 0 < n)
    by_contra! no
    rw [show q = 1 by omega,mul_one] at eq
    apply bad
    rwa [eq]
  have lp : p < n := by nlinarith
  have lq : q < n := by nlinarith
  have dp := (proper p hp lp ⟨q,eq⟩).2
  obtain ⟨cyc,dq⟩ := proper q hq lq qd
  have qp := divisor_prime hn odd qd hq cyc dq
  rw [Nat.totient_prime pp] at dp
  rw [Nat.totient_prime qp] at dq
  have same := Offset.incompatible eq pp qp dp dq
  exact ns (by rw [eq,same,Nat.sqrt_eq,pow_two])

end BitRace.ShortSeeds

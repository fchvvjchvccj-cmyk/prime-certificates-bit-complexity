import BitRace.Replay.SeedProducts
import BitRace.Replay.SeedLocal

/-! Only moduli up to the square of a cube-root bound are needed.
A larger prime cofactor is excluded by counting distinct products. -/
namespace BitRace.ShortSeeds.Fiber
variable {n w T s U : ℕ}

theorem structure_step (hn : 1 < n) (ns : n.sqrt^2 ≠ n)
    (top : n < w^3) (ht : T ≤ w) (low : 2 ≤ T) (many : 2^153*w^8 < T^14)
    (ok : Rich n T) (small : ∀ m : ℕ, 1 < m → m ∣ n → m ≤ w^2 →
      IsCyclic (ZMod m)ˣ ∧ m.totient ∣ n-1) : n.Prime := by
  have unit := units_of_rich hn ok
  have odd := Nat.coprime_two_right.mp (unit 2 (by decide) low).symm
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
  have qp : q.Prime := by
    by_contra comp
    let r := q.minFac
    have pr : r.Prime := Nat.minFac_prime (by omega : q ≠ 1)
    have hr := pr.one_lt
    have dv : r ∣ q := Nat.minFac_dvd q
    have min : p ≤ r := Nat.minFac_le_of_dvd hr (dv.trans qd)
    have sq : r^2 ≤ q := Nat.minFac_sq_le_self (by omega : 0 < q) comp
    have bound : p*r ≤ w^2 := by
      by_contra! gt
      have rw' : w < r := by
        by_contra! no
        exact gt.not_ge ((Nat.mul_le_mul (min.trans no) no).trans_eq (pow_two w).symm)
      apply top.not_ge
      calc
        _ = w^2*w := pow_succ _ _
        _ ≤ p*r*r := Nat.mul_le_mul gt.le rw'.le
        _ = p*r^2 := by ring
        _ ≤ p*q := Nat.mul_le_mul_left _ sq
        _ = _ := eq.symm
    have dv' : p*r ∣ n := by rw [eq];exact Nat.mul_dvd_mul_left p dv
    have lo : 1 < p*r := by nlinarith
    obtain ⟨cyc,dd⟩ := small _ lo dv' bound
    have fake := divisor_prime hn odd dv' lo cyc dd
    have same := ((Nat.dvd_prime fake).mp (dvd_mul_right p r)).resolve_left pp.ne_one
    nlinarith
  have pq : p ≤ q := Nat.minFac_le_of_dvd hq qd
  by_cases short : q ≤ w^2
  · have a := (small p hp ⟨q,eq⟩ (pq.trans short)).2
    have b := (small q hq qd short).2
    rw [Nat.totient_prime pp] at a
    rw [Nat.totient_prime qp] at b
    have same := Offset.incompatible eq pp qp a b
    exact ns (by rw [eq,same,Nat.sqrt_eq,pow_two])
  have hi := lt_of_not_ge short
  have pw : p < w := by
    by_contra! no
    apply top.not_ge
    rw [pow_succ',eq]
    exact Nat.mul_le_mul no hi.le
  have up := unequal eq hp qp ((Nat.pow_le_pow_left ht 2).trans_lt hi) (by omega) ok
  exact many.not_ge (up.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

theorem prime (hn : 1 < n) (ns : n.sqrt^2 ≠ n)
    (top : n < w^3) (ht : T ≤ w) (low : 2 ≤ T) (many : 2^153*w^8 < T^14)
    (hs : 1 ≤ s) (enough : s^2 < T)
    (span : (3*(2*U+1))^(2*s) ≤ T^(s-1)) (room : s^2*w^2 < (T*U)^2)
    (ok : Rich n T) : n.Prime := by
  apply structure_step hn ns top ht low many ok
  intro m hm dv le
  exact local_units hn hs low enough span ok hm dv
    ((Nat.mul_le_mul_left _ le).trans_lt room)

end BitRace.ShortSeeds.Fiber

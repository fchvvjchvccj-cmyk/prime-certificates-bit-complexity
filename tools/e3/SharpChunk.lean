import tools.e3.IntervalBand

/-! 先从 Q! 中除去许多份小阶乘，再估计剩余素数对数的总量。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}

theorem chunks (d k : ℕ) :
    d.factorial^k ∣ (d*k).factorial ∧
    (d*k).factorial ≤ d.factorial^k*k^(d*k) := by
  constructor
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.mul_succ]
      exact (Nat.mul_dvd_mul ih dvd_rfl).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  · induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_mul,← Nat.factorial_mul_ascFactorial]
      apply (Nat.mul_le_mul ih (Nat.ascFactorial_le_pow_add (d*k) k)).trans
      rw [Nat.factorial_succ,pow_add,← Nat.succ_mul,mul_pow,mul_pow,Nat.succ_eq_add_one]
      exact le_of_eq (by ring)

theorem removed {k : ℕ} (h : Band S Q) (eq : Q=d*k) (lo : ∀ q ∈ S, d < q) :
    Q^(∑ q ∈ S, Q/q) ≤ k^(2*Q) := by
  have nz := (Nat.factorial_pos Q).ne'
  have sub : S ⊆ Q.factorial.primeFactors := by
    intro q hq
    obtain ⟨p,lt,_⟩ := h q hq
    exact Nat.mem_primeFactors.mpr ⟨p,p.dvd_factorial.mpr lt.le,nz⟩
  have lower (q : ℕ) (hq : q ∈ S) : Q/q ≤ Q.factorial.factorization q := by
    rw [Nat.factorization_factorial (h q hq).1 (Nat.lt_add_one (Nat.log q Q+1) |>.trans'
      (Nat.lt_succ_self _))]
    simpa only [pow_one] using single_le_sum
      (f:=fun i => Q/q^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log q Q+1+1) by simp)
  let P := ∏ q ∈ S, q^Q.factorial.factorization q
  have cp : P.Coprime (d.factorial^k) := by
    apply Nat.Coprime.prod_left
    intro q a
    have pr := (h q a).1
    exact Nat.Coprime.pow _ _ (pr.coprime_iff_not_dvd.mpr
      (fun z => (lo q a).not_ge (pr.dvd_factorial.mp z)))
  have dv : P ∣ Q.factorial := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization nz]
    exact prod_dvd_prod_of_subset _ _ _ sub
  obtain ⟨fac,upper⟩ := chunks d k
  rw [← eq] at fac upper
  have lim : P ≤ k^Q := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.factorial_pos d) k)
    exact (Nat.le_of_dvd (Nat.factorial_pos _) (cp.symm.mul_dvd_of_dvd_of_dvd fac dv)).trans upper
  calc
    Q^(∑ q ∈ S, Q/q) = ∏ q ∈ S, Q^(Q/q) := by rw [prod_pow_eq_pow_sum]
    _ ≤ ∏ q ∈ S, (q^Q.factorial.factorization q)^2 := by
      apply prod_le_prod
      intro q hq
      rw [← pow_mul,mul_comm,pow_mul]
      exact (Nat.pow_le_pow_left (h q hq).2.2 _).trans
        (Nat.pow_le_pow_right (pow_pos (h q hq).1.pos _) (lower _ hq))
    _ ≤ k^(2*Q) := by rw [prod_pow,mul_comm 2,pow_mul];exact Nat.pow_le_pow_left lim _

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval

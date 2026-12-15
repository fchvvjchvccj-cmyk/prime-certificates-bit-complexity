import tools.e3.GrowClock

/-! 用阶乘控制单个位长段内的素数倒数和。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}

def Band (S : Finset ℕ) (Q : ℕ) : Prop :=
  ∀ q ∈ S, Nat.Prime q ∧ q < Q ∧ Q ≤ q^2

theorem factorial_sum (h : Band S Q) (pos : 1 < Q) :
    ∑ q ∈ S, Q/q ≤ 2*Q := by
  have nz := (Nat.factorial_pos Q).ne'
  have sub : S ⊆ Q.factorial.primeFactors := by
    intro q hq
    obtain ⟨p,lo,_⟩ := h q hq
    exact Nat.mem_primeFactors.mpr ⟨p,p.dvd_factorial.mpr lo.le,nz⟩
  have lower (q : ℕ) (hq : q ∈ S) : Q/q ≤ Q.factorial.factorization q := by
    rw [Nat.factorization_factorial (h q hq).1 (Nat.lt_add_one (Nat.log q Q+1) |>.trans'
      (Nat.lt_succ_self _))]
    simpa only [pow_one] using single_le_sum
      (f:=fun i => Q/q^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log q Q+1+1) by simp)
  have base : (1:ℕ) < Q := pos
  suffices Q^(∑ q ∈ S, Q/q) ≤ Q^(2*Q) from le_of_not_gt (fun lt => this.not_gt (Nat.pow_lt_pow_right base lt))
  calc
    Q^(∑ q ∈ S, Q/q) = ∏ q ∈ S, Q^(Q/q) := by rw [prod_pow_eq_pow_sum]
    _ ≤ ∏ q ∈ S, (q^Q.factorial.factorization q)^2 := by
      apply prod_le_prod
      intro q hq
      rw [← pow_mul,mul_comm,pow_mul]
      exact (Nat.pow_le_pow_left (h q hq).2.2 _).trans
        (Nat.pow_le_pow_right (pow_pos (h q hq).1.pos _) (lower _ hq))
    _ ≤ ∏ q ∈ Q.factorial.primeFactors, (q^Q.factorial.factorization q)^2 := by
      apply prod_le_prod_of_subset_of_one_le sub
      intro q hq _
      exact Nat.one_le_iff_ne_zero.mpr (by have := (Nat.mem_primeFactors.mp hq).1.pos;positivity)
    _ = Q.factorial^2 := by
      rw [prod_pow,← Nat.prod_primeFactors_pow_factorization nz]
    _ ≤ Q^(2*Q) := by rw [mul_comm,pow_mul];exact Nat.pow_le_pow_left (Nat.factorial_le_pow Q) _

theorem half_card (h : Band S Q) : S.card ≤ Q/2 := by
  let f := fun q : ℕ => if q=2 then 0 else q/2
  rw [← card_range (Q/2)]
  apply card_le_card_of_injOn f
  · intro q a
    obtain ⟨p,lt,_⟩ := h q a
    have := p.two_le
    have := p.eq_two_or_odd
    apply mem_range.mpr
    unfold f
    split <;> omega
  · intro q a r b eq
    have pq := (h q a).1
    have pr := (h r b).1
    have := pq.two_le
    have := pr.two_le
    have := pq.eq_two_or_odd
    have := pr.eq_two_or_odd
    unfold f at eq
    split_ifs at eq <;> omega

theorem mass (h : Band S Q) (pos : 1 < Q) :
    ∑ q ∈ S, 1/(q:ℝ) ≤ 5/2 := by
  have hn : (0:ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ S, (↑(Q/q) + (1:ℝ)) := by
      apply sum_le_sum
      intro q hq
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by exact_mod_cast (h q hq).1.pos),mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ Q (h q hq).1.pos).le
    _ ≤ _ := by
      have card := half_card h
      rw [sum_add_distrib,← Nat.cast_sum,sum_const,nsmul_eq_mul,mul_one]
      rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
      exact_mod_cast (show ((∑ q ∈ S, Q/q) + S.card)*2 ≤ Q*5 by have := factorial_sum h pos;omega)

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval

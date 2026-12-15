import BitRace.Replay.SkewGate

/-! 原入口包含关系、新入口的充分门槛，以及全一串在此入口的必然回退。 -/

namespace BitRace.Frame.Factor.Half.Skewed

variable {K n q m : ℕ}

theorem extends_gate (hk : 16384 ≤ K) (hq : q.Prime) (small : q ≤ 2^21) (hn : 1<n)
    (old : rest n q < root n q) : rest n q < lead K n q :=
  old.trans_le (decomposition hk hq small hn).2.1

theorem threshold (hk : 16384 ≤ K) (hq : q.Prime) (small : q ≤ 2^21) (hn : 1<n)
    (wide : (n-1)^3*q^(3*block K q+5) < (q^count n q)^5) :
    rest n q < lead K n q := by
  let k := count n q
  let j := block K q
  have e : 2*k ≤ 3*front k j + 3*j+2 :=
    (split_exp k j (even_two_mul _) (window hk hq small).1).2.2.2.2.2
  have pos := hq.pos
  have eq : n-1=q^k*unitPart n q := (spec hq hn).1
  by_contra! bad
  have h : (q^k)^5 ≤ (n-1)^3*q^(3*j+5) := by
    calc
      _ = q^(k*5) := (pow_mul ..).symm
      _ ≤ q^(k*3+front k j*3+(3*j+5-k%2*3)) := by
        apply Nat.pow_le_pow_right pos
        omega
      _ = (q^k)^3*(lead K n q)^3*q^(3*j+5-k%2*3) := by
        rw [pow_add,pow_add,pow_mul q k,pow_mul q (front k j)];rfl
      _ ≤ (q^k)^3*(rest n q)^3*q^(3*j+5-k%2*3) := by gcongr
      _ = _ := by
        rw [eq,rest,mul_pow,mul_pow,← pow_mul q (count n q%2)]
        change (q^k)^3 * (q^(k%2*3) * _) * _ = _
        rw [show q^(3*j+5) = q^(k%2*3)*q^(3*j+5-k%2*3) by rw [← pow_add];congr 1;omega]
        ring
  exact wide.not_ge h

theorem fallback (hk : 16384 ≤ K) (hq : q.Prime) (small : q ≤ 2^21) (hn : 1<n)
    (thin : (q^count n q)^2 ≤ n-1) : lead K n q ≤ rest n q := by
  have pos := hq.pos
  have le : lead K n q ≤ q^count n q := by
    have := (split_exp (count n q) (block K q) (even_two_mul _) (window hk hq small).1).2.1
    exact Nat.pow_le_pow_right pos (by omega)
  rw [(spec hq hn).1,sq] at thin
  have up := Nat.le_of_mul_le_mul_left thin (pow_pos pos _)
  exact le.trans (up.trans (Nat.le_mul_of_pos_left _ (pow_pos pos _)))

theorem ones_count (hm : 0 < m) :
    count (2^(2*m+1)-1) 3 = 1+m.factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := Nat.multiplicity_pow_sub_pow (by decide : Odd (3:ℕ)) (by decide : 1 < (4:ℕ))
    (by decide) (by decide) hm.ne'
  rw [one_pow,show (4:ℕ)-1=3 from rfl,Nat.multiplicity_self (by decide)] at h
  have pos : 1 < (4:ℕ)^m := one_lt_pow₀ (by decide) hm.ne'
  have eq : 2^(2*m+1)-1-1=2*(4^m-1) := by
    rw [pow_succ,pow_mul,show (2:ℕ)^2=4 from rfl];omega
  rw [count,eq,Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ (2:ℕ)),zero_add,
    Nat.factorization_def _ (by decide),h,Nat.factorization_def _ (by decide)]

theorem ones (hk : 16384 ≤ K) (hm : 4 ≤ m) :
    lead K (2^(2*m+1)-1) 3 ≤ rest (2^(2*m+1)-1) 3 := by
  have h : (3*m)^2+2 ≤ 2^(2*m+1) := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m g ih =>
      rw [show 2*(m+1)+1=2*m+1+2 by omega,pow_add]
      nlinarith
  apply fallback hk (by decide) (by decide) (by
    have z : 0 < (3*m)^2 := by positivity
    omega)
  rw [ones_count (by omega),pow_add,pow_one]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 (Nat.ordProj_le 3 (by omega : m≠0))) 2).trans
    (by omega)

end BitRace.Frame.Factor.Half.Skewed

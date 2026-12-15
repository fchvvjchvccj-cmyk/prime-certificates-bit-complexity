import tools.e3.TenTrial

/-! 双曲线下的整点分块。把全部试除趟数化为平方根长度的商和，再让内核求值。 -/
namespace BitRace.Replay.Composite.LengthGate
open Finset

theorem prefix_sum (n k : ℕ) (h : k ≤ n) :
    (∑ i ∈ range n, if i < k then 1 else 0 : ℕ) = k := by
  have e : (range n).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter,mem_range]; omega
  rw [← sum_filter,e]
  simp

theorem rectangle (b a : ℕ) (lo : a*a ≤ b) (hi : b < (a+1)*(a+1)) :
    harmonic b b + a*a = 2*harmonic b a := by
  have ab : a ≤ b := by nlinarith
  have row (i : ℕ) :
      b/(a+i+1) = ∑ j ∈ range a, if i < b/(j+1)-a then 1 else 0 := by
    have cap : b/(a+i+1) ≤ a := by
      by_contra! h
      have := (Nat.le_div_iff_mul_le (by omega : 0 < a+i+1)).mp h
      nlinarith
    rw [← prefix_sum a _ cap]
    apply sum_congr rfl
    intro j _
    have e : j < b/(a+i+1) ↔ i < b/(j+1)-a := by
      rw [show i < b/(j+1)-a ↔ a+i+1 ≤ b/(j+1) by omega,
        Nat.le_div_iff_mul_le (by omega : 0 < j+1),← Nat.succ_le_iff,
        Nat.le_div_iff_mul_le (by omega : 0 < a+i+1),mul_comm]
    simp only [e]
  have tail : (∑ i ∈ range (b-a), b/(a+i+1)) + a*a = harmonic b a := by
    simp_rw [row]
    rw [sum_comm,show a*a=(∑ _j ∈ range a, a) by simp,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have l := mem_range.mp hj
    have low : a ≤ b/(j+1) := (Nat.le_div_iff_mul_le (by omega)).mpr
      ((Nat.mul_le_mul_left a l).trans lo)
    have := Nat.div_le_self b (j+1)
    rw [prefix_sum _ _ (by omega)]
    omega
  have split : harmonic b b = harmonic b a + ∑ i ∈ range (b-a), b/(a+i+1) := by
    unfold harmonic
    rw [← sum_range_add (fun i => b/(i+1)),Nat.add_sub_of_le ab]
  omega

def short : ℕ → ℕ → ℕ
  | _,0 => 0
  | b,k+1 => short b k+b/(k+1)

theorem short_eq (b a : ℕ) : harmonic b a = short b a := by
  induction a with
  | zero => simp [harmonic,short]
  | succ a ih => unfold harmonic at *;rw [sum_range_succ,ih,short]

theorem without_last (b : ℕ) (pos : 0 < b) : harmonic b b = harmonic b (b-1)+1 := by
  have h : harmonic b (b-1+1) = harmonic b (b-1)+b/(b-1+1) :=
    sum_range_succ (fun i => b/(i+1)) (b-1)
  rwa [Nat.sub_add_cancel pos,Nat.div_self pos] at h

private theorem quotient_value : ∀ j : ℕ, j+1+386*386=2*974717 → j=1800437 := by omega

theorem actual_count : harmonic JetGate.exponent (JetGate.exponent-1) = 1800437 := by
  have a := rectangle JetGate.exponent 386 (by decide) (by decide)
  rw [without_last _ JetGate.exponent_prime.pos,short_eq JetGate.exponent 386,
    show short JetGate.exponent 386=974717 by decide +kernel] at a
  exact quotient_value _ a

theorem cost_from_count (b j : ℕ) (h : b.bits.count true = j) :
    countTime b = 10*b-4*j-b := by
  have p := Focus.Sample.passes_exact b
  rw [h,← count_eq] at p
  omega

theorem actual_price : price JetGate.exponent JetGate.exponent (harmonic JetGate.exponent (JetGate.exponent-1)) = 527219742 := by
  rw [actual_count,price,loading,cost_from_count _ 9 (by decide +kernel)]
  decide +kernel

end BitRace.Replay.Composite.LengthGate

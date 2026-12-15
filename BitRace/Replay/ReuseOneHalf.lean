import BitRace.Replay.ReuseBudget

/-! Exact request count for a long dyadic part and a successful
negative half-power. The input can be hostile after the indicated twos. -/
namespace BitRace.ShortOrder.Prefix.Reuse
open EF.Criterion EF.Criterion.LargeOrder

variable {n a e f c k : ℕ} {l : List ℕ} {auth : ℕ → Bool}

private theorem lo_power (big : Long n f) (dv : f ∣ e) (pos : 0 < e) : Long n e :=
  lt_of_lt_of_le big (Nat.size_le_size (Nat.le_of_dvd pos dv))

theorem twos (ne : c ≠ 0) (pos : 0 < e) (retained : 2 ∣ f)
    (dv : f*2^k ∣ e) (big : Long n (f*2^k)) :
    scan auth n a (List.replicate k 2 ++ l) e f c true = ⟨true,[],[],none⟩ := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero,mul_one] at big
    rw [scan.eq_def,ite_eq_right ne,ite_eq_left big]
  | succ k ih =>
    by_cases done : Long n f
    · rw [scan.eq_def,ite_eq_right ne,ite_eq_left done]
    have he : f*2^(k+1) = f*2*2^k := by rw [pow_succ'];ring
    have high := lo_power big dv pos
    rw [he] at dv big
    have two := retained.trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans dv))
    have fd : f ∣ e/2 := by
      obtain ⟨m,hm⟩ := dv
      rw [hm,show f*2*2^k*m = 2*(f*(2^k*m)) by ring,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact dvd_mul_right _ _
    rw [List.replicate_succ,List.cons_append,jump ne done high ⟨le_rfl,two,fd⟩ retained]
    exact ih (dvd_mul_left _ _) dv big

theorem half_trace (hn : 2 < n) (ha : 0 < a) (lt : a < n)
    (dv : 2^(k+1) ∣ n-1) (big : Long n (2^(k+1)))
    (neg : a^((n-1)/2)%n = n-1) :
    test auth n a (List.replicate (k+1) 2 ++ l) =
      ⟨true,[(n-1)/2],[],none⟩ := by
  have notOne : ¬ Long n 1 := fun h => by have := long_enough h; simp at this;omega
  have high := lo_power big dv (by omega)
  have two : 2 ∣ n-1 := (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans dv
  have acc : accumulate n 1 (n-1) = n-2 := by
    rw [accumulate,one_mul,show n-1+n-1 = n-2+n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : n-2<n)]
  rw [pow_succ'] at dv big
  have done := twos (n := n) (a := a) (auth := auth) (l := l)
    (by omega : n-2 ≠ 0) (by omega : 0 < n-1) (dvd_refl _) dv big
  rw [test,ite_eq_left ⟨ha,lt⟩,List.replicate_succ,List.cons_append,scan,
    ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_right notOne,ite_eq_left high]
  simp [Binary.value,two,neg,show n-1 ≠ 1 by omega,retain,acc,done,withPower]

theorem half_prime (hn : 2 < n) (ha : 0 < a) (lt : a < n)
    (dv : 2^(k+1) ∣ n-1) (big : Long n (2^(k+1)))
    (neg : a^((n-1)/2)%n = n-1) : n.Prime := by
  apply sound (auth := fun _ => false) (l := List.replicate (k+1) 2 ++ []) (a := a)
    (by simp)
  rw [half_trace hn ha lt dv big neg]

end BitRace.ShortOrder.Prefix.Reuse

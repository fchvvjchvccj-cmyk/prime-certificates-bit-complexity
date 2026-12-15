import tools.e3.JetDeadline

/-! 素数位长每个小于它的试除数恰好需要商次加法。最后一个候选只增长，不作加法。 -/
namespace BitRace.Replay.Composite.LengthGate

variable {b d i : ℕ}

theorem add_exact (hp : b.Prime) (hd : 2 ≤ d) (lt : d < b)
    (cont : ∀ r, Path b (.inl inc) d r false b i)
    (fuel k : ℕ) (small : d*k < b) (e : b/d+1 = k+fuel) :
    Path b (.inl add) d (d*k) false b (i+fuel) := by
  induction fuel generalizing k with
  | zero =>
    have := (Nat.le_div_iff_mul_le (show 0 < d by omega)).mpr (show k*d ≤ b by rw [mul_comm];omega)
    omega
  | succ fuel ih =>
    apply Path.step lt (.inr small)
    change Path b (after add (order (d+d*k) b .same)) d (d+d*k) false b (i+fuel)
    rw [show d+d*k = d*(k+1) by ring]
    by_cases h : d*(k+1) < b
    · rw [show order (d*(k+1)) b .same = .less by simp [order,h]]
      exact ih _ h (by omega)
    have ne : b ≠ d*(k+1) := fun a => (Nat.prime_def_lt'.mp hp).2 d hd lt ⟨_,a⟩
    have gt : b < d*(k+1) := by omega
    have := mt (Nat.le_div_iff_mul_le (show 0 < d by omega)).mp
      (show ¬ (k+1)*d ≤ b by rw [mul_comm];omega)
    rw [show fuel=0 by omega,show order (d*(k+1)) b .same = .more by simp [order,h,gt]]
    exact cont _

theorem trial_exact (hp : b.Prime) (fuel d r : ℕ) (pos : 1 ≤ d) (small : d < b)
    (e : d+fuel=b) :
    Path b (.inl inc) d r false b (fuel + (harmonic b (b-1) - harmonic b d)) := by
  induction fuel generalizing d r with
  | zero => omega
  | succ fuel ih =>
    rw [Nat.succ_add]
    apply Path.step small (.inl rfl)
    change Path b (after inc (order (d+1) b .same)) (d+1) (d+1) false b _
    by_cases c : d+1 = b
    · rw [show fuel=0 by omega,show b-1=d by omega,Nat.sub_self,c,
        show order b b .same = .same by simp [order]]
      exact .done
    have lt : d+1 < b := by omega
    rw [show order (d+1) b .same = .less by simp [order,lt]]
    have hh : harmonic b (d+1) = harmonic b d + b/(d+1) := Finset.sum_range_succ _ _
    have le : harmonic b (d+1) ≤ harmonic b (b-1) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have a := add_exact hp (by omega) lt (fun t => ih (d+1) t (by omega) lt (by omega))
      (b/(d+1)) 1 (by simpa using lt) (by omega)
    rw [mul_one] at a
    have nz := Nat.zero_le (b/(d+1))
    rw [show fuel+(harmonic b (b-1)-harmonic b d) = fuel+(harmonic b (b-1)-harmonic b (d+1))+b/(d+1) by rw [hh] at le ⊢; omega]
    exact a

theorem prime_path (hp : b.Prime) :
    Path b (.inl boot) 0 0 false b (harmonic b (b-1)) := by
  have big := hp.one_lt
  have a := trial_exact hp (b-1) 1 1 le_rfl big (by omega)
  have le : harmonic b 1 ≤ harmonic b (b-1) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have eq : harmonic b 1=b := by simp [harmonic]
  rw [show harmonic b (b-1)=b-1+(harmonic b (b-1)-harmonic b 1)+1 by omega]
  exact .step (by omega) (.inl rfl) a

end BitRace.Replay.Composite.LengthGate

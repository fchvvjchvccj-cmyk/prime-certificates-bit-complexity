import BitRace.Replay.GramJoined

/-! Squared row lengths and small-prime obstructions for actual
three-index local product equations. -/
namespace BitRace.Relations.Volume

open Matrix Finset
variable {I : Type} [Fintype I] [DecidableEq I] {E : I → Link I}

def Distinct (E : I → Link I) := ∀ i, (E i).a ≠ (E i).b ∧
  (E i).a ≠ (E i).c ∧ (E i).b ≠ (E i).c

def gram (E : I → Link I) := matrix E * (matrix E)ᵀ

theorem dot (E : I → Link I) (i j : I) :
    gram E i j =
    matrix E i (E j).a + matrix E i (E j).b - matrix E i (E j).c := by
  simp only [gram,Matrix.mul_apply,Matrix.transpose_apply]
  have entry (k) : matrix E j k = basis (E j).a k + basis (E j).b k - basis (E j).c k := by
    simp only [matrix,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  simp only [entry,basis,mul_sub,mul_add,mul_ite,mul_zero,mul_one,sum_sub_distrib,
    sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]

theorem diag_three (dist : Distinct E) (i : I) : gram E i i = 3 := by
  obtain ⟨ab,ac,bc⟩ := dist i
  rw [dot]
  norm_num [matrix,basis,ab,ac,bc,ab.symm,ac.symm,bc.symm]

theorem off_bound (dist : Distinct E) (i j : I) :
    -3 ≤ gram E i j ∧ gram E i j ≤ 3 := by
  have lim (k) : -1 ≤ matrix E i k ∧ matrix E i k ≤ 1 := by
    have ab := (dist i).1
    simp only [matrix,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,basis]
    split_ifs <;> simp_all
  rw [dot]
  have := lim (E j).a
  have := lim (E j).b
  have := lim (E j).c
  omega

theorem det_sq (E : I → Link I) :
    (gram E).det = ((matrix E).det.natAbs:ℤ)^2 := by
  rw [gram,det_mul,det_transpose,Int.natCast_natAbs,sq_abs,sq]

theorem near_int (dist : Distinct E) (pr : (matrix E).det.natAbs.Prime)
    (large : 5 < (matrix E).det.natAbs) : Joined (gram E) := by
  have avoid {d : ℕ} (prime : d.Prime) (le : d ≤ 5) : ¬ (d:ℤ) ∣ (gram E).det := by
    rw [det_sq,← Nat.cast_pow,Int.natCast_dvd_natCast]
    intro h
    have dv := prime.dvd_of_dvd_pow h
    have := ((Nat.dvd_prime pr).mp dv).resolve_left prime.ne_one
    omega
  apply joined _ (diag_three dist) (off_bound dist)
  · exact avoid Nat.prime_two (by decide)
  · exact avoid Nat.prime_three (by decide)
  · exact avoid (by decide : Nat.Prime 5) (by decide)
  · unfold IsSymm gram
    rw [transpose_mul,transpose_transpose]

end BitRace.Relations.Volume

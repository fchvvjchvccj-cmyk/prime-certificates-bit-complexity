import Init

/-!
# Non-accumulating label reduction

A single local order E divides P and a single arithmetic label.  It is
enough for one prime power dividing P to miss each label separately.
Products can accumulate valuations from unrelated labels.  No primality
test, trace-to-order extraction or machine-cost assertion is made here.
-/

namespace BitRace.EF.LabelScale

/-- Euclid's criterion by divisors, independent of a prime API. -/
theorem labelScale {p e P E t : Nat}
    (prime : 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p)
    (hm : p ^ e ∣ P) (hE : E ∣ P) (ht : E ∣ t) (hmiss : ¬ p ^ e ∣ t) :
    E ∣ P / p := by
  obtain ⟨u, rfl⟩ := hE
  by_cases hu : p ∣ u
  · rw [Nat.mul_div_assoc E hu]
    exact Nat.dvd_mul_right _ _
  · have co : Nat.Coprime p u := by
      apply Nat.gcd_eq_one_iff.mpr
      intro d hdp hdu
      rcases prime.2 d hdp with h | h
      · exact h
      · rw [h] at hdu
        exact False.elim (hu hdu)
    have he : p ^ e ∣ E := (co.pow_left e).dvd_of_dvd_mul_right hm
    exact False.elim (hmiss (Nat.dvd_trans he ht))

/-- A multiple of four on the positive side makes all divisors of P
coprime to A, where 2 P = A C + 2. -/
theorem coprime_of_four {A C P m : Nat} (ha : 4 ∣ A)
    (ht : A * C + 2 = 2 * P) (hm : m ∣ P) : Nat.Coprime m A := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hdm hda
  have hdp := Nat.dvd_trans hdm hm
  have hd2 : d ∣ 2 := by
    have hd := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hdp 2)
      (Nat.dvd_mul_right_of_dvd hda C)
    rwa [← ht, Nat.add_sub_cancel_left] at hd
  have dlo := Nat.pos_of_dvd_of_pos hd2 (show 0 < 2 by decide)
  have dhi := Nat.le_of_dvd (show 0 < 2 by decide) hd2
  by_cases h : d = 2
  · rw [h] at hdp
    obtain ⟨a, ha'⟩ := ha
    obtain ⟨v, hv⟩ := hdp
    rw [ha', hv, Nat.mul_assoc 4 a C] at ht
    omega
  · omega

/-- The shifted short labels can be excluded by a single residue. -/
theorem shifted {A C P m j : Nat} (ht : A * C + 2 = 2 * P)
    (hm : m ∣ P) (co : Nat.Coprime m A) (hj : j < C % m) :
    ¬ m ∣ A * j + 2 := by
  intro h
  have hd := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hm 2) h
  rw [← ht, Nat.add_sub_add_right, ← Nat.mul_sub] at hd
  have hdiff := co.dvd_of_dvd_mul_left hd
  have hle : j ≤ C := Nat.le_trans (Nat.le_of_lt hj) (Nat.mod_le _ _)
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by
    have : 2 ≤ A * C + 2 := Nat.le_add_left _ _
    omega)
  have hjm := Nat.lt_trans hj (Nat.mod_lt C hm0)
  have he : C % m = j := by
    calc
      _ = (j + (C - j)) % m :=
        congrArg (fun v => v % m) (Nat.add_sub_of_le hle).symm
      _ = j := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiff, Nat.add_zero,
          Nat.mod_mod, Nat.mod_eq_of_lt hjm]
  omega

def lower (A C H : Nat) : Nat :=
  max (H * H) ((H * C + A * H - H * H) / (A * H + 1))

def upper (A C H : Nat) : Nat :=
  (H * C + H * H) / (A * H - 1)

def firstMultiple (m L : Nat) : Nat :=
  ((L + m - 1) / m) * m

theorem first_le {m L D : Nat} (hm : 0 < m) (hL : L ≤ D) (hd : m ∣ D) :
    firstMultiple m L ≤ D := by
  obtain ⟨d, rfl⟩ := hd
  have h : (L + m - 1) / m < d + 1 := by
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [Nat.succ_mul, Nat.mul_comm d m]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right m (Nat.le_of_lt_succ h))
    (Nat.le_of_eq (Nat.mul_comm d m))

/-- Both long indices force their product into the closed integer window. -/
theorem window {A C H i j : Nat} (ha : 1 < A) (hh : 0 < H)
    (hc : C = A * (i * j) + (i + j)) (hi : H ≤ i) (hj : H ≤ j) :
    lower A C H ≤ i * j ∧ i * j ≤ upper A C H := by
  have hsum : H * (i + j) ≤ i * j + H * H := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hd := Nat.mul_le_mul_left d hj
    rw [Nat.mul_add H (H + d) j, Nat.mul_add H H d, Nat.add_mul H d j,
      Nat.mul_comm H d]
    omega
  have hbase : H * C = A * H * (i * j) + H * (i + j) := by
    rw [hc, Nat.mul_add, ← Nat.mul_assoc H A, Nat.mul_comm H A]
  unfold lower upper
  constructor
  · apply Nat.max_le_of_le_of_le (Nat.mul_le_mul hi hj)
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos (A * H))).mpr
    rw [Nat.succ_mul, Nat.mul_add_one (i * j) (A * H), Nat.mul_comm (i * j) (A * H)]
    omega
  · have hp := Nat.mul_le_mul_left A hh
    rw [Nat.mul_one] at hp
    apply (Nat.le_div_iff_mul_le (show 0 < A * H - 1 by omega)).mpr
    rw [Nat.mul_comm (i * j)]
    have hu := Nat.mul_le_mul_right (i * j) (Nat.sub_le (A * H) 1)
    omega

/-- The two divisibility constraints are on the SAME E.  This is the
positive split branch only.  No factorization of P or product over the
window is needed.  The last comparison works for an empty window too. -/
theorem scale_of_split {A C P H i j E p e : Nat}
    (prime : 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p)
    (ha : 4 ∣ A) (ha1 : 1 < A) (ht : A * C + 2 = 2 * P)
    (hc : C = A * (i * j) + (i + j)) (hi : 0 < i)
    (hh : 0 < H) (hm : p ^ e ∣ P) (hsize : H ≤ p ^ e)
    (hr : H ≤ C % (p ^ e)) (hgap : upper A C H < firstMultiple (p ^ e) (lower A C H))
    (hE : E ∣ P) (hleft : E ∣ A * i) (hright : E ∣ A * j + 2) :
    E ∣ P / p := by
  have co := coprime_of_four ha ht hm
  by_cases li : i < H
  · apply labelScale prime hm hE hleft
    intro h
    exact Nat.not_dvd_of_pos_of_lt hi (Nat.lt_of_lt_of_le li hsize)
      (co.dvd_of_dvd_mul_left h)
  by_cases lj : j < H
  · exact labelScale prime hm hE hright
      (shifted ht hm co (Nat.lt_of_lt_of_le lj hr))
  have band := window ha1 hh hc (Nat.le_of_not_gt li) (Nat.le_of_not_gt lj)
  have hd := Nat.dvd_mul_right_of_dvd hleft j
  rw [Nat.mul_assoc] at hd
  apply labelScale prime hm hE hd
  intro h
  have hfirst := first_le (Nat.lt_of_lt_of_le hh hsize) band.1
    (co.dvd_of_dvd_mul_left h)
  exact Nat.not_le_of_gt hgap (Nat.le_trans hfirst band.2)

end BitRace.EF.LabelScale

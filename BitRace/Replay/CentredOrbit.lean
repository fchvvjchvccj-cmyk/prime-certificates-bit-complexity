import BitRace.Replay.CentredCheck

/-! Use the exponent-alignment certificates from OrbitRace.
All powers of a signed unit are again signed units. -/
namespace BitRace.Centred
open PowerClass
variable {n L p i : ℕ} {N : ℤ}

def Compatible (n L : ℕ) := ∃ N : ℤ, |N| = n ∧ (L:ℤ) ∣ N-1

theorem sign_power (ok : Compatible n L) (i : ℕ) :
    (n:ℤ)^i ≡ 1 [ZMOD L] ∨ (n:ℤ)^i ≡ -1 [ZMOD L] := by
  obtain ⟨m,size,h⟩ := ok
  have e : (1:ℤ) ≡ m [ZMOD L] := Int.modEq_iff_dvd.mpr h
  rw [← size]
  rcases le_total 0 m with lo|hi
  · rw [abs_of_nonneg lo]
    left
    simpa using e.symm.pow i
  · rw [abs_of_nonpos hi]
    have r : (-m)^i ≡ (-1:ℤ)^i [ZMOD L] := e.symm.neg.pow i
    rcases neg_one_pow_eq_or ℤ i with a|a
    · exact Or.inl (a ▸ r)
    · exact Or.inr (a ▸ r)

theorem usable (ok : Compatible n L) (hit : Orbit n L p) :
    ∃ z : ℤ, |1+(L:ℤ)*z| = p := by
  obtain ⟨k,_,eq⟩ := hit
  have same := Int.natCast_modEq_iff.mpr eq
  rw [Nat.cast_pow] at same
  rcases sign_power ok k with a|a
  · obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (same.trans a).symm
    exact ⟨z,by rw [show 1+(L:ℤ)*z=p by omega,abs_of_nonneg (by positivity)]⟩
  · obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (same.trans a).symm
    exact ⟨-z,by rw [mul_neg,show 1+ -((L:ℤ)*z) = -(p:ℤ) by omega,abs_neg,
      abs_of_nonneg (by positivity)]⟩

theorem from_plan {T : PowerClass.Plan n} (good : T.Valid) (sign : Compatible n T.base) :
    Signs n T.base := fun _ hp dv => usable sign ((Plan.sound good).2.2 _ hp dv)

end BitRace.Centred

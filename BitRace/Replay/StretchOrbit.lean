import BitRace.Replay.StretchExit
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! A concrete nontrivial 19-slot family. Divisibility by a norm t² + 19
forces the order-nine orbit, even for repeated prime factors. No primality
assertion about the input itself is made. -/
namespace BitRace.PowerClass.Stretch.Nineteen

variable {p n t : ℕ}

theorem four_order (res : n%19=4) : orderOf (n : ZMod 19) = 9 := by
  have eq : (n : ZMod 19) = 4 := by
    apply (ZMod.natCast_eq_natCast_iff' n 4 19).mpr
    exact res
  rw [eq]
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact orderOf_eq_prime_pow (x:=(4:ZMod 19)) (p:=3) (n:=1) (by decide +kernel)
    (by decide +kernel)

theorem square_table : ∀ z : ZMod 19, z*z ≠ 0 →
    ∃ j : Fin 9, z*z = (4:ZMod 19)^j.val := by decide +kernel

theorem reciprocal (hp : p.Prime) (odd : p ≠ 2) (diff : p ≠ 19)
    (hit : p ∣ t^2+19) : IsSquare (p : ZMod 19) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  rw [Nat.cast_add,Nat.cast_pow] at zero
  have square : IsSquare (↑(-((19:ℕ):ℤ)) : ZMod p) := by
    refine ⟨(t:ZMod p),?_⟩
    rw [Int.cast_neg,Int.cast_natCast,← pow_two]
    exact (eq_neg_of_add_eq_zero_left zero).symm
  have unit : (↑(-((19:ℕ):ℤ)) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg,Int.cast_natCast,neg_ne_zero]
    exact ZMod.prime_ne_zero _ _ diff
  have sym := (legendreSym.eq_one_iff p unit).mpr square
  rw [legendreSym.at_neg odd, ZMod.χ₄_eq_neg_one_pow
    ((Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr odd)] at sym
  apply (legendreSym.eq_one_iff' 19 (ZMod.prime_ne_zero _ _ diff.symm)).mp
  rw [legendreSym.quadratic_reciprocity' odd (by decide : (19:ℕ) ≠ 2)]
  have sign : (-1:ℤ)^(p/2*(19/2)) = (-1:ℤ)^(p/2) := by
    rw [Nat.mul_comm,pow_mul,show (-1:ℤ)^((19:ℕ)/2) = -1 by decide]
  rw [sign]
  exact sym

theorem orbit (res : n%19=4) (odd : Odd n) (norm : n ∣ t^2+19) :
    1 < 19 ∧ n.Coprime 19 ∧ ∀ p : ℕ, p.Prime → p ∣ n →
      ∃ i < orderOf (n : ZMod 19), p ≡ n^i [MOD 19] := by
  have cop : n.Coprime 19 := by
    rw [Nat.coprime_comm,Nat.Coprime,Nat.gcd_rec,res]
    decide
  refine ⟨by decide,cop,?_⟩
  intro p hp dvd
  have diff : p ≠ 19 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd dvd
    omega
  have p2 : p ≠ 2 := by
    rintro rfl
    exact odd.not_two_dvd_nat dvd
  obtain ⟨z,sq⟩ := reciprocal hp p2 diff (dvd.trans norm)
  have pn : (p:ZMod 19) ≠ 0 := by
    let : Fact p.Prime := ⟨hp⟩
    let : Fact (Nat.Prime 19) := ⟨by decide⟩
    exact ZMod.prime_ne_zero _ _ diff.symm
  obtain ⟨j,eq⟩ := square_table z (by rwa [← sq])
  have e : (n:ZMod 19) = 4 := (ZMod.natCast_eq_natCast_iff' n 4 19).mpr res
  refine ⟨j.val,by rw [four_order res];exact j.isLt,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,e,sq,eq]

end BitRace.PowerClass.Stretch.Nineteen

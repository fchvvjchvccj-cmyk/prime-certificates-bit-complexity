import BitRace.CoinRace

/-! A partial split contributes its degree, without a
Frobenius-stability witness, factorization, or labeled root. -/
namespace BitRace.PowerClass.Degree
open Polynomial UniqueFactorizationMonoid
variable {n h p : ℕ}

theorem divisor [Fact p.Prime] (cp : p.Coprime h)
    {P : (ZMod p)[X]} (dvd : P ∣ cyclotomic h (ZMod p)) :
    period p h ∣ P.natDegree := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => rw [natDegree_zero];exact dvd_zero _
  | h₂ x u => rw [natDegree_eq_zero_of_isUnit u];exact dvd_zero _
  | h₃ x f nz prime ih =>
    have dx := (dvd_mul_left x f).trans dvd
    have df := (dvd_mul_right f x).trans dvd
    have len := natDegree_of_dvd_cyclotomic_of_irreducible
      (show Fintype.card (ZMod p)=p^1 by simp) cp df prime.irreducible
    have size : f.natDegree=period p h := by rw [unit_period cp,len];simp
    rw [natDegree_mul prime.ne_zero nz,size]
    exact dvd_add (dvd_refl _) (ih dx)

theorem projection (cp : n.Coprime h) {P : (ZMod n)[X]}
    (mon : P.Monic) (dvd : P ∣ cyclotomic h (ZMod n)) (hp : p.Prime) (dv : p ∣ n) :
    period p h ∣ P.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom dv (ZMod p)
  have d := Polynomial.map_dvd φ dvd
  rw [map_cyclotomic] at d
  rw [← mon.natDegree_map φ]
  exact divisor (cp.of_dvd_left dv) d

theorem force [NeZero h] [IsCyclic (ZMod h)ˣ] (cp : n.Coprime h) (u : p.Coprime h)
    (fits : period p h ∣ period n h) : Orbit n h p := by
  rw [unit_period cp,unit_period u] at fits
  obtain ⟨i,le,eq⟩ := Shift.same_cycle fits
  have res := congrArg (fun g : (ZMod h)ˣ => (g:ZMod h)) eq
  rw [Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,ZMod.coe_unitOfCoprime,← Nat.cast_pow] at res
  exact ⟨i,le.trans_eq (unit_period cp).symm,(ZMod.natCast_eq_natCast_iff _ _ _).mp res.symm⟩

theorem local_degree [NeZero h] [IsCyclic (ZMod h)ˣ] (hi : 1<h) (cp : n.Coprime h)
    {P : (ZMod n)[X]} (mon : P.Monic) (dvd : P ∣ cyclotomic h (ZMod n))
    (pass : Nat.gcd P.natDegree h.totient ∣ period n h) : Restricts n h := by
  refine ⟨hi,cp,?_⟩
  intro p hp dv
  have u := cp.of_dvd_left dv
  apply force cp u
  exact (Nat.dvd_gcd (projection cp mon dvd hp dv)
    ((returns (by omega) u).mpr (Nat.ModEq.pow_totient u))).trans pass

end BitRace.PowerClass.Degree

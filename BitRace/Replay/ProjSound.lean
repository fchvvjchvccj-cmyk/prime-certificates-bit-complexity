import BitRace.DegreeRace

/-! Two leading units pin down a constant output. Projection
works at every prime divisor of n. -/
namespace BitRace.PowerClass.Degree.Projective
open Polynomial Finset
variable {n h p : ℕ} {F : Piece n}

def Pass (h : ℕ) (F : Piece n) :=
  IsUnit F.left.leadingCoeff ∧ IsUnit F.right.leadingCoeff ∧
    F.left*F.right=C (F.left.leadingCoeff*F.right.leadingCoeff) * cyclotomic h (ZMod n) ∧
    Nat.gcd F.left.natDegree h.totient ∣ period n h

theorem project (cp : n.Coprime h) (ok : Pass h F)
    (hp : p.Prime) (dv : p ∣ n) : period p h ∣ F.left.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom dv (ZMod p)
  have unit : IsUnit (C (F.left.leadingCoeff*F.right.leadingCoeff)) := (ok.1.mul ok.2.1).map C
  have div : F.left ∣ cyclotomic h (ZMod n) := by
    apply unit.dvd_mul_left.mp
    rw [← ok.2.2.1]
    exact dvd_mul_right _ _
  have v := Polynomial.map_dvd φ div
  rw [map_cyclotomic] at v
  rw [← natDegree_map_of_leadingCoeff_ne_zero φ (ok.1.map φ).ne_zero]
  exact divisor (cp.of_dvd_left dv) v

theorem sound [NeZero h] [IsCyclic (ZMod h)ˣ] (hi : 1<h)
    (cp : n.Coprime h) (ok : Pass h F) : Restricts n h := by
  refine ⟨hi,cp,?_⟩
  intro p hp dv
  have u := cp.of_dvd_left dv
  apply force cp u
  exact (Nat.dvd_gcd (project cp ok hp dv)
    ((returns (by omega) u).mpr (Nat.ModEq.pow_totient u))).trans ok.2.2.2

end BitRace.PowerClass.Degree.Projective

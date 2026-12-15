import BitRace.Replay.ProjBias
import BitRace.Replay.ProjSound

/-! Verifying constant output by differences. The true
normalization is fixed automatically by the highest coefficient. -/
namespace BitRace.PowerClass.Degree.Projective
open Polynomial Finset Shift.Packed
variable {h n A B : ℕ} [Fact h.Prime] [Nontrivial (ZMod n)]
    {x y : ZMod h → ℕ} {P Q : (ZMod n)[X]}

theorem criterion (p : Represents P A x) (q : Represents Q B y)
    (total : P.natDegree+Q.natDegree=h.totient) (j : ZMod h) :
    P*Q = C (P.leadingCoeff*Q.leadingCoeff) * cyclotomic h (ZMod n) ↔
      ∀ i, cyc x y i ≡ cyc x y j [MOD n] := by
  let z := cyc (centred n A x) (centred n B y)
  have hp : h.Prime := Fact.out
  have low : P.natDegree+Q.natDegree < h := by rw [total,Nat.totient_prime hp];have := hp.pos;omega
  have eq : P*Q=pol z := by
    have raw := exact_product (centred n A x) (centred n B y) (by rwa [p.2,q.2])
    rwa [p.2,q.2] at raw
  rw [← flat n A B]
  change _ ↔ ∀ i, z i=z j
  constructor
  · intro r i
    rw [eq,← constant] at r
    have each (k : ZMod h) : z k=P.leadingCoeff*Q.leadingCoeff := by
      have e := congrArg (fun f : (ZMod n)[X] => f.coeff k.val) r
      rwa [of_slot,of_slot] at e
    exact (each i).trans (each j).symm
  · intro s
    have r : P*Q=C (z j)*cyclotomic h (ZMod n) := by
      rw [eq,← constant]
      exact congrArg pol (funext s)
    have d := congrArg (fun f : (ZMod n)[X] => f.coeff (P.natDegree+Q.natDegree)) r
    simp only [coeff_mul_degree_add_degree,coeff_C_mul] at d
    have cm := cyclotomic.monic h (ZMod n)
    have top : (cyclotomic h (ZMod n)).coeff h.totient=1 := by
      simpa only [natDegree_cyclotomic] using cm.coeff_natDegree
    rw [total,top,mul_one] at d
    rwa [d]

theorem conclude {F : Piece n} (cp : n.Coprime h)
    (p : Represents F.left A x) (q : Represents F.right B y)
    (total : F.left.natDegree+F.right.natDegree=h.totient)
    (lu : IsUnit F.left.leadingCoeff) (ru : IsUnit F.right.leadingCoeff)
    (cut : Nat.gcd F.left.natDegree h.totient ∣ period n h)
    (j : ZMod h) (accept : ∀ i, cyc x y i ≡ cyc x y j [MOD n]) : Restricts n h :=
  sound (F:=F) (show h.Prime from Fact.out).one_lt cp
    ⟨lu,ru,(criterion p q total j).mpr accept,cut⟩

end BitRace.PowerClass.Degree.Projective

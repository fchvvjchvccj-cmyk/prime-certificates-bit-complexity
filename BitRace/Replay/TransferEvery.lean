import BitRace.Replay.TransferProjection

/-! Even for an unlucky evaluation point, every target label that
passes can be obtained from one simple source and a unit exponent. -/
namespace BitRace.PowerClass.Scalar.Transfer
open Polynomial Finset
open scoped Classical
variable {p h t c v a s r : ℕ} {Q : ℤ[X]}

theorem obtain_all (hp : p.Prime) (source : Accept p h t c)
    (q : Resolvent p h t Q) (small : h < p) (dv : v ∣ h) (target : Accept p v s r) :
    ∃ a < v, a.Coprime v ∧ reuse p h t c Q v a s = r := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have hi : 0 < h := by have := source.1;omega
  have hv : 0 < v := by have := target.1;omega
  let : NeZero v := ⟨hv.ne'⟩
  obtain ⟨z,tag⟩ := mark (K := K) source
  obtain ⟨y,hit⟩ := mark (K := K) target
  have r0 := tag.1.pow hi (Nat.div_mul_cancel dv).symm
  obtain ⟨a,le,ca,eq⟩ := r0.isPrimitiveRoot_iff.mp hit.1
  have m : (LocalNorm.reduce K (probe p v s)).eval y = r :=
    (hit.2 _ ((mem_primitiveRoots hv).mpr hit.1)).mpr (here hv target.2.1 _)
  rw [evaluate p s hv hit.1] at m
  refine ⟨a,le,ca,?_⟩
  apply read_eq tag q (simple_of_accept q hp source) source.1 source.2.1 small _ target.2.2.1
  intro x hx
  have t' := request_value hi hv dv ca tag.1 source.2.1 s x hx
  rw [pow_mul,eq] at t'
  exact t'.trans m

theorem equals_source (hp : p.Prime) (source : Accept p h t c)
    (q : Resolvent p h t Q) (small : h < p) : reuse p h t c Q h 1 t = c := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have hi : 0 < h := by have := source.1;omega
  obtain ⟨z,tag⟩ := mark (K := K) source
  have m : (LocalNorm.reduce K (probe p h t)).eval z = c :=
    (tag.2 _ ((mem_primitiveRoots hi).mpr tag.1)).mpr (here hi source.2.1 _)
  rw [evaluate p t hi tag.1] at m
  apply read_eq tag q (simple_of_accept q hp source) source.1 source.2.1 small _ source.2.2.1
  intro x hx
  have e := request_value hi hi (dvd_refl _) (Nat.coprime_one_left _) tag.1 source.2.1 t x hx
  rw [Nat.div_self hi,mul_one,pow_one] at e
  exact e.trans m

end BitRace.PowerClass.Scalar.Transfer

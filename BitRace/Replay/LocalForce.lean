import BitRace.Replay.LocalSimple
import BitRace.Replay.LocalSpread

/-! A single selected primitive root has to be fixed by the
Frobenius of every prime factor. Hence the common local order. -/
namespace BitRace.LocalNorm
open Polynomial Finset
variable {h n p : ℕ} {K : Type} [Field K] {f : ℤ[X]}

theorem stable [Fact p.Prime] [CharP K p] (f : ℤ[X]) (x : K) :
    (reduce K f).eval (x^p) = ((reduce K f).eval x)^p := by
  let φ := frobenius K p
  have fixed : (reduce K f).map φ = reduce K f := by
    rw [reduce,Polynomial.map_map]
    have e : φ.comp (Int.castRingHom K) = Int.castRingHom K := Subsingleton.elim _ _
    rw [e]
  change (reduce K f).eval (φ x) = φ ((reduce K f).eval x)
  conv_lhs => rw [← fixed]
  rw [eval_map,eval₂_at_apply]

theorem restrict_to (K : Type) [Field K] [CharP K p] [Fact p.Prime] (hp : p.Prime)
    (dv : p ∣ n) (ok : Pass n h f) :
    (reduce K (equation h f)).coeff 0 = 0 ∧
    (reduce K (equation h f)).coeff 1 ≠ 0 := by
  obtain ⟨_,_,a,b⟩ := ok
  rw [reduce,coeff_map,coeff_map,Int.coe_castRingHom,CharP.intCast_eq_zero_iff K p,
    Ne,CharP.intCast_eq_zero_iff K p,Int.natCast_dvd,Int.natCast_dvd]
  exact ⟨dv.trans (Int.natCast_dvd.mp a), hp.coprime_iff_not_dvd.mp
    (b.of_dvd_left dv)⟩

theorem force_order [CharP K p] [Fact p.Prime] (hp : p.Prime) (dv : p ∣ n)
    (ok : Pass n h f) {z : K} (hz : IsPrimitiveRoot z h) : h ∣ p-1 := by
  have pos := ok.1
  have cp := ok.2.1.symm.of_dvd_left dv
  have pair := restrict_to K hp dv ok
  rw [spread f hz] at pair
  obtain ⟨x,mem,zero,uniq⟩ := (alone (primitiveRoots h K) (fun t => (reduce K f).eval t)).mp pair
  have root := (mem_primitiveRoots pos).mp mem
  have fixed : x^p = x := uniq _ ((mem_primitiveRoots pos).mpr (root.pow_of_coprime p cp))
    ((stable f x).trans (by rw [zero,zero_pow hp.ne_zero]))
  apply (root.pow_eq_one_iff_dvd _).mp
  apply mul_right_cancel₀ (root.ne_zero pos.ne')
  rw [← pow_succ,Nat.sub_add_cancel hp.one_lt.le,one_mul,fixed]

theorem local_order (hp : p.Prime) (dv : p ∣ n) (ok : Pass n h f) : h ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have nzero : (h:K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact hp.coprime_iff_not_dvd.mp (ok.2.1.symm.of_dvd_left dv)
  let : NeZero (h:K) := ⟨nzero⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K h
  exact force_order hp dv ok hz

theorem common (ok : Pass n h f) : ShortSeeds.Fourth.Common n h :=
  fun _ hp dv => local_order hp dv ok

end BitRace.LocalNorm

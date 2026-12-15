import BitRace.OffsetRace

/-! Compress all cyclic membership witnesses into a single replacement
row. No discrete logarithms or factorization of the determinant. -/
namespace BitRace.ShortSeeds
open BitRace.Relations

variable {I : Type} [DecidableEq I] [Fintype I] {G : Type} [CommGroup G]
    {x : I → G} {A : Matrix I I ℤ} {D : ℕ}

def Pivot (A : Matrix I I ℤ) (i : I) (v : I → ℤ) :=
  A.det.natAbs.Coprime (A.updateRow i v).det.natAbs

theorem lifts (rows : ∀ j, eval x (A j) = 1) {i : I} {v : I → ℤ}
    (good : Pivot A i v) (k : I) : x k ∈ Subgroup.zpowers (eval x v) := by
  let H := Subgroup.zpowers (eval x v)
  let φ := QuotientGroup.mk' H
  let y (j : I) := φ (x j)
  have law (w : I → ℤ) : eval y w = φ (eval x w) := by
    simp only [eval,y,map_prod,map_zpow]
  have old (j) : eval y (A j) = 1 := by rw [law,rows,map_one]
  have fixed : eval y v = 1 := by
    rw [law]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  have changed (j) : eval y ((A.updateRow i v) j) = 1 := by
    by_cases hit : j = i
    · subst j
      simpa using fixed
    · simpa [hit] using old j
  have div := Nat.dvd_gcd (order_divides old k) (order_divides changed k)
  unfold Pivot at good
  rw [good.gcd_eq_one,Nat.dvd_one,orderOf_eq_one_iff] at div
  exact (QuotientGroup.eq_one_iff _).mp div

theorem annihilates (rows : ∀ j, eval x (A j) = 1)
    (small : A.det.natAbs ∣ D) (v : I → ℤ) : eval x v ^ D = 1 := by
  rw [eval,← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  have ord : x i ^ D = 1 := orderOf_dvd_iff_pow_eq_one.mp ((order_divides rows i).trans small)
  rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,ord,one_zpow]

theorem cyclic [Finite G] (rows : ∀ j, eval x (A j) = 1) {i : I} {v : I → ℤ}
    (good : Pivot A i v) (small : A.det.natAbs ∣ D) :
    ∃ g : G, g^D = 1 ∧ ∀ k, ∃ l : ℕ, g^l = x k := by
  refine ⟨eval x v,annihilates rows small _,fun k => ?_⟩
  obtain ⟨l,h⟩ := mem_powers_iff_mem_zpowers.mpr (lifts rows good k)
  exact ⟨l,h⟩

end BitRace.ShortSeeds

import BitRace.Replay.PeriodBase

/-! Projecting a checked integer input to any characteristic p
dividing it. For a prime input a single irreducible factor suffices. -/
namespace BitRace.PowerClass
open Polynomial Finset
variable {n h p : ℕ} {K : Type} [Field K] {P : (ZMod n)[X]}

theorem stable [Fact p.Prime] [CharP K p] (φ : ZMod n →+* K)
    (P : (ZMod n)[X]) (x : K) :
    (P.map φ).eval (x^p) = ((P.map φ).eval x)^p := by
  let σ := frobenius K p
  have fixed : (P.map φ).map σ = P.map φ := by
    rw [Polynomial.map_map,show σ.comp φ = φ from Subsingleton.elim _ _]
  change (P.map φ).eval (σ x) = σ ((P.map φ).eval x)
  conv_lhs => rw [← fixed]
  rw [eval_map,eval₂_at_apply]

theorem Pass.constrain (ok : Pass n h P) (prime : p.Prime) (dv : p ∣ n) :
    Orbit n h p := by
  let : Fact p.Prime := ⟨prime⟩
  let F := AlgebraicClosure (ZMod p)
  let φ := ZMod.castHom dv F
  obtain ⟨high,cop,mon,deg,div,move⟩ := ok
  have pos : 0 < h := by omega
  let : NeZero (h:F) := ⟨by
    rw [Ne,CharP.cast_eq_zero_iff F p]
    exact prime.coprime_iff_not_dvd.mp (cop.of_dvd_left dv)⟩
  have q := mon.map φ
  have d := (mon.natDegree_map φ).trans deg
  have nz : (P.map φ).degree ≠ 0 := by
    rw [degree_eq_natDegree q.ne_zero,d]
    exact_mod_cast (live pos cop).ne'
  obtain ⟨z,root⟩ := IsAlgClosed.exists_root _ nz
  have hroot := root.dvd (Polynomial.map_dvd φ div)
  rw [map_cyclotomic,isRoot_cyclotomic_iff] at hroot
  have m := Polynomial.map_dvd φ move
  rw [map_comp,Polynomial.map_pow,map_X] at m
  refine contained pos hroot q.ne_zero d m root ?_
  rw [IsRoot.def,stable φ P z,root.eq_zero,zero_pow prime.ne_zero]

theorem reduced_power (P : (ZMod n)[X]) (dv : P ∣ cyclotomic h (ZMod n)) :
    P ∣ P.comp (X^n)-P.comp (X^(n%h)) := by
  have h1 : P ∣ X^h-1 := dv.trans (cyclotomic.dvd_X_pow_sub_one _ _)
  have e : X^n - X^(n%h) = ((∑ i ∈ range (n/h), ((X: (ZMod n)[X])^h)^i)*(X^h-1))*X^(n%h) := by
    rw [geom_sum_mul,sub_mul,one_mul,← pow_mul,← pow_add,add_comm (h*(n/h)),Nat.mod_add_div]
  have d : P ∣ X^n-X^(n%h) := by
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
  have t := d.trans (sub_dvd_eval_sub _ _ (P.map C))
  rw [eval_map,eval_map] at t
  exact t

theorem available (prime : n.Prime) (pos : 1 < h) (cop : n.Coprime h) :
    ∃ P, Pass n h P := by
  let : Fact n.Prime := ⟨prime⟩
  have not_unit : ¬IsUnit (cyclotomic h (ZMod n)) := by
    intro u
    have e := natDegree_le_of_dvd (show cyclotomic h (ZMod n) ∣ (1 : (ZMod n)[X]) from u.dvd) one_ne_zero
    rw [natDegree_one,natDegree_cyclotomic] at e
    exact (Nat.totient_pos.mpr (by omega : 0 < h)).not_ge e
  obtain ⟨Q,mon,irr,dv⟩ := exists_monic_irreducible_factor _ not_unit
  have degree := natDegree_of_dvd_cyclotomic_of_irreducible
    (show Fintype.card (ZMod n) = n^1 by simp) cop dv irr
  have form : Q.comp (X^n) = Q^n := by
    have e := map_frobenius_expand n Q
    rw [ZMod.frobenius_zmod, map_id,expand_eq_comp_X_pow] at e
    exact e
  refine ⟨Q,pos,cop,mon,?_,dv,?_⟩
  · rw [unit_period cop,degree]
    simp
  · have a : Q ∣ Q.comp (X^n) := by rw [form]; exact dvd_pow_self _ prime.ne_zero
    exact (dvd_sub_right a).mp (reduced_power _ dv)

end BitRace.PowerClass

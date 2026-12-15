import RaceJacGrid
import RaceJacTheta

/-! 用公共分母清除分式理想。计数定理把数域构造与有限比较分开。 -/
namespace BitRace.Jac
open Ideal Finset
variable {S : Type*} [CommRing S] [IsDedekindDomain S]

omit [IsDedekindDomain S] in
theorem clearIdeal {a t v : S} {J : Ideal S}
    (cop : IsCoprime t v) (den : ∀ z ∈ J, t ∣ a*z) (hit : v ∣ a) :
    Ideal.span {a} * J ≤ Ideal.span {t*v} := by
  rw [Ideal.span_singleton_mul_le_iff]
  intro z hz
  exact Ideal.mem_span_singleton.mpr (cop.mul_dvd (den z hz) (dvd_mul_of_dvd_left hit _))

theorem excludeIdeal {a t v : S} {J : Ideal S}
    (cop : IsCoprime t v) (den : ∀ z ∈ J, t ∣ a*z)
    (pos : 0 < absNorm (Ideal.span {a}) * absNorm J)
    (strict : absNorm (Ideal.span {a}) * absNorm J <
      absNorm (Ideal.span {t}) * absNorm (Ideal.span {v})) : ¬v ∣ a := by
  intro h
  have d := absNorm_dvd_absNorm_of_le (clearIdeal cop den h)
  rw [←Ideal.span_singleton_mul_span_singleton,map_mul,map_mul] at d
  exact (not_lt_of_ge (Nat.le_of_dvd pos d)) strict

variable {W C T H : Type} [Fintype W] [Fintype C] [Fintype H]
  [CommGroup T] [Fintype T] [DecidableEq T]

theorem count (cls : W → C) (z : W → T) (top : W → H)
    (θ : T →* T) (sep : ∀ x y, cls x=cls y → z x=z y → x=y)
    (act : ∀ x y, cls x=cls y → top x=top y → θ (z x)=θ (z y)) :
    Fintype.card W ≤ Fintype.card θ.ker * (Fintype.card C * Fintype.card H) := by
  classical
  rw [←Fintype.card_prod]
  apply fiberBound (fun w => (cls w,top w))
  intro j
  let s := univ.filter (fun w => (cls w,top w)=j)
  change s.card ≤ _
  by_cases empty : s.Nonempty
  · obtain ⟨r,hr⟩ := empty
    have pair (x : s) : cls x=cls r ∧ top x=top r := by
      exact Prod.mk.inj (((mem_filter.mp x.2).2).trans (mem_filter.mp hr).2.symm)
    let f : s → θ.ker := fun x => ⟨z x / z r, by
      change θ (z x / z r)=1
      rw [map_div,act x r (pair x).1 (pair x).2,div_eq_mul_inv,mul_inv_cancel]⟩
    have inj : Function.Injective f := by
      intro x y e
      apply Subtype.ext
      apply sep _ _ ((pair x).1.trans (pair y).1.symm)
      exact div_left_inj.mp (congrArg Subtype.val e)
    simpa using Fintype.card_le_of_injective f inj
  rw [not_nonempty_iff_eq_empty.mp empty,card_empty]
  exact Nat.zero_le _

theorem finiteGate {n D h L : ℕ} (cls : W → C) (z : W → T) (top : W → H)
    (θ : T →* T) (sep : ∀ x y, cls x=cls y → z x=z y → x=y)
    (act : ∀ x y, cls x=cls y → top x=top y → θ (z x)=θ (z y))
    (ker : Fintype.card θ.ker ≤ D) (classes : Fintype.card C ≤ h)
    (capacity : ¬n.Prime → Fintype.card H ≤ L)
    (gate : D*(h*L)<Fintype.card W) : n.Prime := by
  by_contra bad
  exact (not_lt_of_ge ((count cls z top θ sep act).trans
    (Nat.mul_le_mul ker (Nat.mul_le_mul classes (capacity bad))))) gate

#print axioms excludeIdeal
#print axioms count
#print axioms finiteGate
end BitRace.Jac

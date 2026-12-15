import BitRace.Replay.HalfField
import BitRace.Replay.HalfPair

/-! A covering set of quotient classes suffices to annihilate
all requested shifts, without selecting a single orbit. -/
namespace BitRace.PowerClass.Shift.Short
open Finset Polynomial
variable {n h B : ℕ} [Fact h.Prime] {G : Type} [CommGroup G] [Finite G]
    {K : Type} [Field K] {z : K}

theorem auxiliary (hz : IsPrimitiveRoot z h) {x : K} (root : x^h=1) :
    x=1 ∨ ∃ u : U h, x=z^slot u := by
  obtain ⟨i,hi,eq⟩ := hz.eq_pow_of_pow_eq_one root
  by_cases e : i=0
  · exact Or.inl (by rw [← eq,e,pow_zero])
  have ph : h.Prime := Fact.out
  have cop : i.Coprime h := (ph.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) hi)).symm
  refine Or.inr ⟨ZMod.unitOfCoprime i cop,?_⟩
  rw [slot,ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt hi,eq]

theorem full (π : U h →* G) (onto : Function.Surjective π) (hp : n.Prime)
    (cp : n.Coprime h) (unit : π (ZMod.unitOfCoprime n cp)=1)
    (D : Finset (U h)) (T : Finset G)
    (pairs : ∀ a ∈ D, ∀ x : G, x ∈ T ∨ π a*x ∈ T)
    (room : n^T.card < B^Nat.card G) (small : B ≤ n) :
    ∃ w : G → ℤ, (∀ i, (w i).natAbs < B) ∧
      Valid n h (D.image slot) (vec h (codes n w ∘ π)) := by
  classical
  let : Fact n.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod n)
  let φ := algebraMap (ZMod n) K
  have ph : h.Prime := Fact.out
  let : NeZero (h:K) := ⟨by
    rw [Ne,CharP.cast_eq_zero_iff K n]
    exact hp.coprime_iff_not_dvd.mp cp⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K h
  obtain ⟨w,size,nontriv,erase⟩ := meet π onto cp unit φ hz.pow_eq_one T room small
  let f := vec h (codes n w ∘ π)
  have deg := degree ph.one_lt (codes n w ∘ π)
  refine ⟨w,size,ph.one_lt,cp,deg,?_,?_,?_⟩
  · obtain ⟨i,nz⟩ := nontriv
    obtain ⟨u,rfl⟩ := onto i
    exact ⟨slot u,by rw [get];exact isUnit_iff_ne_zero.mpr nz⟩
  · apply eq_of_points φ ph.pos hz (narrow ph.one_lt _ f) deg
    intro x hx
    rw [evaluation φ hx,fold hx]
    exact keep π cp unit _ φ hx
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    apply dvd_of_points φ ph.pos hz
    intro x hx
    rw [Polynomial.map_mul,eval_mul,evaluation φ hx]
    rcases auxiliary hz hx with rfl|⟨u,rfl⟩
    · rw [vanish,zero_mul]
    rcases pairs v hv (π u) with left|right
    · rw [erase u left,zero_mul]
    · rw [← pow_mul,mul_comm (slot u),same hz.pow_eq_one (slot_mul v u),
        erase (v*u) (by rwa [map_mul]),mul_zero]

end BitRace.PowerClass.Shift.Short

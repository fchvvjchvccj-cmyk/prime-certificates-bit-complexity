import BitRace.Replay.QuotientFlow

/-! Use the original scaled marker for the common evaluation.
The solver still enters on exactly the restored five-track frame. -/
namespace BitRace.PowerClass.Scalar.Triangular
open Finset Focus
open scoped Classical
variable {p K M n : ℕ} {D : Finset Bits}

def seed (K n : ℕ) (z : Bits) := ((Marked.base z:ZMod n)*Dispatch.scale K n).val

theorem inject (K : ℕ) (hp : p.Prime) (big : 131072 ≤ p.size)
    (len : ∀ z ∈ D, z.length = Sample.width 1 p.size) :
    Set.InjOn (seed K p) ↑D := by
  let : Fact p.Prime := ⟨hp⟩
  have fits (z) (hz : z ∈ D) : Marked.base z < p := (Brief.short_raw
    (show 12*(z.length+4) < p.size by rw [len z hz];exact Brief.short_length big (by decide))).2.1
  intro z hz w hw eq
  have h := congrArg (fun u : ℕ => (u:ZMod p)) eq
  simp only [seed,ZMod.natCast_zmod_val] at h
  have same := mul_right_cancel₀ (Dispatch.scale_ne hp (by omega) K) h
  exact Marked.injective (((ZMod.natCast_eq_natCast_iff _ _ _).mp same).eq_of_lt_of_lt
    (fits z hz) (fits w hw))

theorem scaled_loss (hp : p.Prime) (hb : 131072 ≤ p.size) (hi : M ≤ p.size)
    (len : ∀ z ∈ D, z.length = Sample.width 1 p.size)
    (no : ∀ z ∈ D, ¬ (Active K M p z ∧ Ready p (seed K p z))) :
    D.card ≤ threshold p^8+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let L := AlgebraicClosure (ZMod p)
  let tag (z : Bits) := (seed K p z : L)
  let live' (z : Bits) := Active K M p z
  have ok : (D.filter live').card ≤ threshold p ^ 8 := by
    have inj : Set.InjOn tag ↑(D.filter live') := by
      intro z hz w hw eq
      have a : seed K p z < p := ZMod.val_lt _
      have b : seed K p w < p := ZMod.val_lt _
      exact inject K hp hb len (mem_filter.mp hz).1 (mem_filter.mp hw).1
        (cast_one (p := p) (K := L) a b eq)
    have sub : (D.filter live').image tag ⊆ allBad L p := by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      obtain ⟨mem,run⟩ := mem_filter.mp hz
      by_contra escape
      exact no z mem ⟨run,ready (K := L) escape⟩
    rw [← card_image_of_injOn inj]
    exact (card_le_card sub).trans size_bound
  have blocked (z) (hz : z ∈ D.filter (fun w => ¬ live' w)) :
      12*(z.length+4) < p.size ∧ Frame.reject K p (Marked.base z) = true := by
    obtain ⟨mem,dead⟩ := mem_filter.mp hz
    refine ⟨by rw [len z mem];exact Brief.short_length hb (by decide),?_⟩
    by_contra h
    exact dead ⟨hi,Dispatch.Job.no_even_prime hp (by omega),len z mem,Bool.eq_false_iff.mpr h⟩
  have only : (D.filter (fun w => ¬ live' w)).card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz w hw
    exact Brief.only_one hp (by omega) (blocked z hz).1 (blocked w hw).1
      (blocked z hz).2 (blocked w hw).2
  rw [← card_filter_add_card_filter_not live']
  exact Nat.add_le_add ok only

end BitRace.PowerClass.Scalar.Triangular

import BitRace.Replay.ScalarNet

/-! Uniform simultaneous separation on the actual short marked
word. Count the discarded twelfth-power leaf as well. -/
namespace BitRace.PowerClass.Scalar
open Finset Focus
open scoped Classical
variable {p K M : ℕ} {D : Finset Bits}

theorem allowance (hb : 131072 ≤ p.size) :
    2*p.size*(threshold p ^ 8 + 1) < 2 ^ Sample.width 1 p.size := by
  have s := (Sample.logarithm hb).1
  have big : 2+p.size.size+height p*8 ≤ Sample.width 1 p.size := by
    unfold Sample.width Sample.amount height
    rcases le_total (p.size.size+4) 32 with low|high
    · rw [max_eq_left low]
      nlinarith
    · rw [max_eq_right high]
      nlinarith
  have positive : 0 < 2^(height p*8) := by positivity
  rw [threshold,← pow_mul]
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) big)
  rw [pow_add,pow_add]
  have strict := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self p.size) positive
  have some := Nat.mul_le_mul_left p.size positive
  nlinarith

theorem lose (hp : p.Prime) (big : 131072 ≤ p.size)
    (len : ∀ z ∈ D, z.length = Sample.width 1 p.size)
    (no : ∀ z ∈ D, ¬ Ready p (Marked.base z)) : D.card ≤ threshold p ^ 8 := by
  let : Fact p.Prime := ⟨hp⟩
  let L := AlgebraicClosure (ZMod p)
  let cast (z : Bits) := (Marked.base z : L)
  have fits (z) (hz : z ∈ D) : Marked.base z < p := (Brief.short_raw
    (show 12*(z.length+4) < p.size by rw [len z hz];exact Brief.short_length big (by decide))).2.1
  have inj : Set.InjOn cast ↑D := fun z hz w hw h =>
    Marked.injective (cast_one (p := p) (K := L) (fits z hz) (fits w hw) h)
  have small : D.image cast ⊆ allBad L p := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    by_contra escape
    exact no z hz (ready (K := L) escape)
  rw [← card_image_of_injOn inj]
  exact (card_le_card small).trans size_bound

def Active (K M p : ℕ) (z : Bits) :=
  Focus.live (Brief.keep K) M (Sample.width 1) p z

theorem loss (hp : p.Prime) (hb : 131072 ≤ p.size) (hi : M ≤ p.size)
    (len : ∀ z ∈ D, z.length = Sample.width 1 p.size)
    (no : ∀ z ∈ D, ¬ (Active K M p z ∧ Ready p (Marked.base z))) :
    D.card ≤ threshold p^8+1 := by
  let live' (z : Bits) := Active K M p z
  have ok : (D.filter live').card ≤ threshold p ^ 8 := by
    apply lose hp hb
    · exact fun z hz => len z (mem_filter.mp hz).1
    · intro z hz r
      obtain ⟨mem,active⟩ := mem_filter.mp hz
      exact no z mem ⟨active,r⟩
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

end BitRace.PowerClass.Scalar

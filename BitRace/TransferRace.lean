import BitRace.Replay.TransferCache
import BitRace.Replay.TransferEvery

/-! Simultaneous reuse on the original scaled 343-bit sampler at
the boundary. Sources may be selected after reading the seed. -/
namespace BitRace.PowerClass.Scalar.Transfer
open Finset Focus Triangular
open scoped Classical
variable {p s K M : ℕ} {D : Finset Bits}

def Reusable (p s : ℕ) :=
  Ready p s ∧ ∀ (h t c : ℕ) (Q : Polynomial ℤ),
    h ≤ threshold p ^ 2 → Accept p h t c → Resolvent p h t Q → Covers p h t c Q s

theorem all_requests (hp : p.Prime) (hb : 131072 ≤ p.size) (hi : M ≤ p.size)
    (len : ∀ z ∈ D, z.length = Sample.width 1 p.size)
    (no : ∀ z ∈ D, ¬ (Active K M p z ∧ Reusable p (seed K p z))) :
    D.card ≤ threshold p^8+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let L := AlgebraicClosure (ZMod p)
  let tag (z : Bits) := (seed K p z : L)
  have inj : Set.InjOn tag ↑D := by
    intro z hz w hw eq
    have a : seed K p z < p := ZMod.val_lt _
    have b : seed K p w < p := ZMod.val_lt _
    exact inject K hp hb len hz hw (cast_one (p := p) (K := L) a b eq)
  let E := D.filter fun z => Frame.reject K p (Marked.base z) = true
  have only : E.card ≤ 1 := by
    have small (z) (hz : z ∈ E) : 12*(z.length+4) < p.size := by
      rw [len z (mem_filter.mp hz).1]
      exact Brief.short_length hb (by decide)
    apply card_le_one.mpr
    intro z hz w hw
    exact Brief.only_one hp (by omega) (small z hz) (small w hw) (mem_filter.mp hz).2
      (mem_filter.mp hw).2
  have sub : D.image tag ⊆ allBad L p ∪ E.image tag := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    apply mem_union.mpr
    by_cases a : Frame.reject K p (Marked.base z) = true
    · exact Or.inr (mem_image_of_mem tag (mem_filter.mpr ⟨hz,a⟩))
    left
    by_contra escape
    apply no z hz
    refine ⟨⟨hi,Dispatch.Job.no_even_prime hp (by omega),len z hz,Bool.eq_false_iff.mpr a⟩,
      ready (K := L) escape,?_⟩
    exact fun _ _ _ _ cap ok q => bulk (K := L) ok q hb cap escape
  rw [← card_image_of_injOn inj]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add size_bound (card_image_le.trans only)))

open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {a c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (T : Engine e d (Brief.keep K) M (Sample.width 1) S)

theorem frozen [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (reliable : ∀ n z, Active K M n z → T.yes n z = true → Triangular.Found n (seed K n z))
    (service : ∀ p : ℕ, p.Prime → M ≤ p.size →
      ∀ z, Active K M p z → Reusable p (seed K p z) → T.yes p z = true)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee 1) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 1) n c) : D3.Frozen := by
  apply Sample.frozen T (by decide) (by decide) (show 0 ≤ 18 by decide) hk hm _ _ e2 e3
  · exact fun n z hit yes => Triangular.sound (reliable n z hit yes)
  · intro p hp hi D len no
    have hb : 131072 ≤ p.size := by omega
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (all_requests (K := K) hp hb hi len ?_))
      (allowance hb)
    exact fun z hz hit => no z hz ⟨hit.1,service p hp hi z hit.1 hit.2⟩

end BitRace.PowerClass.Scalar.Transfer

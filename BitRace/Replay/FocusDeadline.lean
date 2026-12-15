import BitRace.Replay.FocusCore

/-! 只对真正送到后继的叶收取后继费用。原始完整叶包含改写前的全部随机位。 -/

namespace BitRace.Focus
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Dispatch Marked.MontGuard
variable {K n p M b : ℕ} {S : Type} {w : ℕ → ℕ} {F : Rewrite K} {z : Bits}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

namespace Engine
open Handoff
variable {A : Type} {P : Plan A} {fee : ℕ → ℕ} {a c : ℕ}
    {T : Engine e d F M w S}


def Fixed (K M : ℕ) (w fee : ℕ → ℕ) : Prop :=
  ∀ b ≥ M, fee b + pack K b (w b) + 1 ≤ CM.V b ∧ fee b + 3*b + 3 ≤ CM.V b

theorem Timed.exit (h : T.Timed fee P) (path : live F M w n z) :
    (P.tree n).time z =
      fee n.size+pack K n.size (w n.size)+T.steps n (F.word n z) := by
  obtain ⟨big,ho,len,stop⟩ := path
  rw [h.time n z len,T.exact_work big ho len,used,stop]
  simp [add_assoc]

theorem Timed.iff_due (h : T.Timed fee P) (rent : Fixed K M w fee)
    (big : M ≤ n.size) (c : ℕ) :
    (∀ z ∈ (P.tree n).leaves, (P.tree n).time z+1 ≤ CM.V n.size+c) ↔ T.Due fee n c := by
  constructor
  · intro lim z hit
    have := lim z ((h.leaf n z).mpr hit.2.2.1)
    rwa [h.exit hit] at this
  · intro due z hz
    have len := (h.leaf n z).mp hz
    by_cases hit : live F M w n z
    · rw [h.exit hit];exact due z hit
    obtain ⟨odd,even⟩ := rent _ big
    rw [h.time n z len]
    by_cases ho : Odd n
    · have stop : Frame.reject K n (Marked.base (F.word n z)) = true := by
        by_contra no
        exact hit ⟨big,ho,len,Bool.eq_false_iff.mpr no⟩
      rw [T.exact_work big ho len,used,ite_eq_left stop]
      omega
    rw [work,ite_eq_right (not_lt.mpr big),ite_eq_right ho]
    omega

theorem Timed.rate (h : T.Timed fee P) (big : M ≤ p.size) (good : T.Good p (2*p.size)) :
    2 * (p.size : ℚ) * (1 - (P.tree p).mass) < 1 := by
  let D := (P.tree p).bad
  have len (z) (hz : z ∈ D) := (h.leaf p z).mp (Finset.mem_filter.mp hz).1
  have count := good D len (fun z hz hit => (Finset.mem_filter.mp hz).2
    ((h.accepts p z (len _ hz)).trans ((T.yes_iff big (len _ hz)).mpr hit)))
  apply OrderSample.rare (u := D.card) le_rfl
  intro z hz
  rw [len z hz]
  exact Nat.size_le.mpr count

theorem Timed.pays (h : T.Timed fee P) (rent : Fixed K M w fee)
    (lenOk : Fits F M w) (large : 245+2*a ≤ p.size) (big : M ≤ p.size)
    (good : T.Good p (2*p.size)) (due : T.Due fee p a) : (P.tree p).Pays p.size := by
  apply OrderSample.pays_of_rare large _ ((h.iff_due rent big a).mpr due) (h.rate big good)
  intro z hz
  rw [(h.leaf p z).mp hz]
  have := (lenOk _ big).2
  omega

theorem Timed.bound (h : T.Timed fee P) (rent : Fixed K M w fee)
    (big : M ≤ n.size) (lim : T.Due fee n c) (z : Bits) :
    (P.tree n).time z+1 ≤ CM.V n.size+c := by
  obtain ⟨v,hv,le⟩ := (P.tree n).dominated z
  exact (Nat.succ_le_succ le).trans ((h.iff_due rent big c).mpr lim _ hv)

end Engine
end BitRace.Focus

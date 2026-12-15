import BitRace.Replay.HalfProof
import BitRace.Replay.HalfGap

/-! Transfer a covering design on the small quotient to a
compressed shift packet over the input ring. -/
namespace BitRace.PowerClass.Shift.Short
open Finset
variable {n h L B b : ℕ} [Fact h.Prime]

noncomputable abbrev subgroup (cp : n.Coprime h) := Subgroup.zpowers (ZMod.unitOfCoprime n cp)
abbrev Classes (cp : n.Coprime h) := U h ⧸ subgroup cp
noncomputable abbrev proj (cp : n.Coprime h) := QuotientGroup.mk' (subgroup cp)

theorem size (cp : n.Coprime h) : Nat.card (Classes cp) = Lower.index n h := by
  have ph : h.Prime := Fact.out
  exact (Subgroup.index_eq_card _).symm.trans (Lower.index_eq ph.one_lt cp)

theorem projects (cp : n.Coprime h) :
    proj cp (ZMod.unitOfCoprime n cp) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)

theorem cover (cp : n.Coprime h) {D : Finset (U h)}
    (hit : Hits (D.image (proj cp))) : Blocks n h (D.image slot) := by
  classical
  intro x hx cx no
  let t := ZMod.unitOfCoprime x cx
  have nz : proj cp t ≠ 1 := by
    intro eq
    have yes : t ∈ subgroup cp := (QuotientGroup.eq_one_iff _).mp eq
    have o := (unit_orbit cp t).mpr yes
    rw [show (t:ZMod h).val=x by
      rw [show (t:ZMod h)=(x:ZMod h) from ZMod.coe_unitOfCoprime _ _,ZMod.val_natCast_of_lt hx]] at o
    exact no o
  obtain ⟨i,_,hi⟩ := hit (proj cp t) nz
  obtain ⟨u,hu,e⟩ := mem_image.mp hi
  have mem : t^i/u ∈ subgroup cp := QuotientGroup.eq_iff_div_mem.mp
    ((map_pow (proj cp) t i).trans e.symm)
  obtain ⟨j,hj,eq⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp mem)
  refine ⟨slot u,mem_image_of_mem _ hu,i%period x h,Nat.mod_lt _ (live
    (show h.Prime from Fact.out).pos cx),j,by rw [unit_period cp];exact mem_range.mp hj,?_⟩
  apply ((periodic (show h.Prime from Fact.out).pos cx).mpr (Nat.mod_modEq i _)).trans
  have same : t^i=u*(ZMod.unitOfCoprime n cp)^j := by rw [mul_comm,eq,div_mul_cancel]
  have v := congrArg (fun w : U h => (w:ZMod h)) same
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,slot,
    ZMod.natCast_zmod_val]
  simpa only [t,Units.val_pow_eq_pow_val,Units.val_mul,ZMod.coe_unitOfCoprime] using v

def Slim (cp : n.Coprime h) (b L : ℕ) :=
  ∃ (D : Finset (U h)) (w : Classes cp → ℤ),
    D.card ≤ L ∧ (∀ i, (w i).natAbs.size ≤ b) ∧ Blocks n h (D.image slot) ∧
      Valid n h (D.image slot) (vec h (codes n w ∘ proj cp))

theorem Slim.make (cp : n.Coprime h) (hp : n.Prime)
    (D T : Finset (Classes cp)) (hit : Hits D) (away : Apart D T) (card : D.card ≤ L)
    (room : n^T.card < B^Nat.card (Classes cp)) (small : B ≤ n)
    (bound : B ≤ 2^b) : Slim cp b L := by
  classical
  choose rep back using QuotientGroup.mk'_surjective (subgroup cp)
  let V := D.image rep
  have restore : V.image (proj cp) = D := by
    rw [show V=D.image rep from rfl,image_image]
    exact (image_congr (g:=id) (fun x _ => back x)).trans image_id
  have pairs : ∀ a ∈ V, ∀ x, x ∈ T ∨ proj cp a*x ∈ T := by
    intro a ha x
    exact away _ (restore ▸ mem_image_of_mem (proj cp) ha) x
  obtain ⟨w,sz,v⟩ := full (proj cp) (QuotientGroup.mk'_surjective _) hp cp (projects cp)
    V T pairs room small
  exact ⟨V,w,card_image_le.trans card,fun i => Nat.size_le.mpr ((sz i).trans_le bound),
    cover cp (by rwa [restore]),v⟩

end BitRace.PowerClass.Shift.Short

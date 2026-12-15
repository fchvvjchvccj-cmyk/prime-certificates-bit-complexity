import BitRace.Replay.ShiftCyclic
import BitRace.Replay.ShiftAll

/-! Convert one representative per prime-order subgroup in the
quotient to a finite set of shifts modulo the auxiliary h. -/
namespace BitRace.PowerClass.Shift
open Finset
variable {n h : ℕ} [NeZero h]

theorem unit_orbit (cp : n.Coprime h) (u : (ZMod h)ˣ) :
    Orbit n h (u:ZMod h).val ↔ u ∈ Subgroup.zpowers (ZMod.unitOfCoprime n cp) := by
  classical
  rw [mem_zpowers_iff_mem_range_orderOf,← unit_period cp,mem_image]
  constructor
  · rintro ⟨i,hi,r⟩
    refine ⟨i,mem_range.mpr hi,Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,← Nat.cast_pow]
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val] at r
    exact r.symm
  · rintro ⟨i,hi,e⟩
    refine ⟨i,mem_range.mp hi,?_⟩
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,← e,
      Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Nat.cast_pow]

theorem lift {G : Type} [CommGroup G] [Finite G] (N : Subgroup G)
    [IsCyclic (G ⧸ N)] :
    ∃ S : Finset G, S.card ≤ N.index.primeFactors.card ∧
      (∀ a ∈ S, a ∉ N) ∧
      ∀ x : G, x ∉ N → ∃ a ∈ S, ∃ i < orderOf x, x^i/a ∈ N := by
  classical
  let π := QuotientGroup.mk' N
  obtain ⟨T,size,away,blocks⟩ := taps (G ⧸ N)
  choose rep hit using QuotientGroup.mk'_surjective N
  refine ⟨T.image rep,card_image_le.trans (by rw [Subgroup.index_eq_card];exact size),?_,?_⟩
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    intro yes
    apply away y hy
    rw [← hit y]
    exact (QuotientGroup.eq_one_iff _).mpr yes
  · intro x hx
    have nz : π x ≠ 1 := fun eq => hx ((QuotientGroup.eq_one_iff x).mp eq)
    obtain ⟨i,_,hi⟩ := blocks _ nz
    refine ⟨rep (π x ^ i),mem_image_of_mem _ hi,i % orderOf x,Nat.mod_lt _ (orderOf_pos x),?_⟩
    rw [pow_mod_orderOf,← QuotientGroup.eq_iff_div_mem]
    change π (x^i) = π (rep (π x ^ i))
    exact (map_pow π x i).trans (hit _).symm

theorem shifts (hi : 1 < h) (cp : n.Coprime h)
    [IsCyclic ((ZMod h)ˣ ⧸ Subgroup.zpowers (ZMod.unitOfCoprime n cp))] :
    ∃ A, Outside n h A ∧ Blocks n h A ∧ A.card ≤ (Lower.index n h).primeFactors.card ∧
      ∀ a ∈ A, a < h ∧ a.Coprime h := by
  classical
  let g := ZMod.unitOfCoprime n cp
  let N := Subgroup.zpowers g
  obtain ⟨S,cap,away,hit⟩ := lift N
  let val (u : (ZMod h)ˣ) := (u:ZMod h).val
  refine ⟨S.image val,?_,?_,card_image_le.trans (by rw [← Lower.index_eq hi cp];exact cap),?_⟩
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact fun o => away u hu ((unit_orbit cp u).mp o)
  · intro x hx cx bad
    let t := ZMod.unitOfCoprime x cx
    have fail : t ∉ N := by
      intro yes
      have o := (unit_orbit cp t).mpr yes
      rw [show (t:ZMod h).val=x by
        rw [show (t:ZMod h)=(x:ZMod h) from ZMod.coe_unitOfCoprime _ _,
          ZMod.val_natCast,Nat.mod_eq_of_lt hx]] at o
      exact bad o
    obtain ⟨u,hu,i,hi',mem⟩ := hit t fail
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp mem)
    refine ⟨val u,mem_image_of_mem _ hu,i,by rw [unit_period cx]; exact hi',
      j,by rw [unit_period cp]; exact mem_range.mp hj,?_⟩
    have eq : t^i=u*g^j := by rw [mul_comm,e,div_mul_cancel]
    have v := congrArg (fun w : (ZMod h)ˣ => (w:ZMod h)) eq
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,
      show ((val u:ℕ):ZMod h)=(u:ZMod h) from ZMod.natCast_zmod_val _]
    simpa only [t,g,Units.val_pow_eq_pow_val,Units.val_mul,ZMod.coe_unitOfCoprime] using v
  · intro a ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime u⟩

end BitRace.PowerClass.Shift

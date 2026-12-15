import BitRace.Replay.ShiftMod

/-! Existence for arbitrary auxiliary moduli. The cyclic case
admits a smaller set of shifts. -/
namespace BitRace.PowerClass.Shift
open Finset
variable {n h : ℕ}

theorem any_units (hi : 1 < h) (cp : n.Coprime h) :
    ∃ A, Outside n h A ∧ Blocks n h A ∧ A.card ≤ h ∧
      ∀ a ∈ A, a < h ∧ a.Coprime h := by
  classical
  let A := (range h).filter (fun x => x.Coprime h ∧ ¬ Orbit n h x)
  have pos : 0 < h := by omega
  refine ⟨A,fun _ ha => (mem_filter.mp ha).2.2,?_,
    (card_le_card (filter_subset _ _)).trans_eq (card_range _),?_⟩
  · intro x hx u no
    refine ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,u,no⟩,1%period x h,Nat.mod_lt _ (live pos u),
      0,live pos cp,?_⟩
    simpa only [pow_one,pow_zero,mul_one] using
      (periodic pos u).mpr (Nat.mod_modEq 1 (period x h))
  · intro a ha
    exact ⟨mem_range.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩

theorem prime_mod (hp : n.Prime) (ph : h.Prime) (cp : n.Coprime h) :
    ∃ A f, Blocks n h A ∧ Valid n h A f ∧ A.card ≤ (Lower.index n h).primeFactors.card ∧
      ∀ a ∈ A, a < h ∧ a.Coprime h := by
  let : Fact h.Prime := ⟨ph⟩
  let N := Subgroup.zpowers (ZMod.unitOfCoprime n cp)
  let : IsCyclic ((ZMod h)ˣ ⧸ N) :=
    isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  obtain ⟨A,away,b,cap,ok⟩ := shifts ph.one_lt cp
  obtain ⟨f,v⟩ := supply hp ph.one_lt cp away
  exact ⟨A,f,b,v,cap,ok⟩

theorem only_one (hp : n.Prime) (ph : h.Prime) (cp : n.Coprime h)
    {q r : ℕ} (pq : q.Prime) (idx : Lower.index n h=q^r) :
    ∃ A f, Blocks n h A ∧ Valid n h A f ∧ A.card ≤ 1 := by
  obtain ⟨A,f,b,v,cap,_⟩ := prime_mod hp ph cp
  refine ⟨A,f,b,v,cap.trans ?_⟩
  rw [idx]
  have sub : (q^r).primeFactors ⊆ {q} := by
    intro a ha
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp ha
    exact mem_singleton.mpr ((Nat.dvd_prime pq).mp (pr.dvd_of_dvd_pow dv) |>.resolve_left pr.ne_one)
  exact (card_le_card sub).trans_eq (card_singleton _)

end BitRace.PowerClass.Shift

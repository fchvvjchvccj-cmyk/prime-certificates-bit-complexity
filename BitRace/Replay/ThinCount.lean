import BitRace.Replay.ThinGrow

/-! Two existing labels do not provide a quadratic number of
independent small ratios. Count distinct residue values, not just
coordinate addresses. -/
namespace BitRace.ShortSeeds.Atoms.Thin
open Finset

variable {n H : ℕ} {S : Finset ℕ} {e : Ends ℕ}

def used (e : Ends ℕ) (S : Finset ℕ) := S.image e.L ∪ S.image e.R

theorem room (hb : 131072 ≤ n.size) (hh : H ≤ n.size^2/12) :
    H^(2*(2*n.size.size)+1) < n := by
  let b := n.size
  let r := b.size
  have lo : 18 ≤ r := Nat.lt_size.mpr hb
  have step (a : ℕ) (h : 18 ≤ a) : 10*a^2 < 2^(a-1) := by
    induction a,h using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      rw [show a+1-1 = a-1+1 by omega,pow_succ (2:ℕ)]
      nlinarith
  have up : 10*r^2 < b := (step r lo).trans_le (Nat.lt_size.mp (by omega : r-1 < b.size))
  have size : H < 2^(r*2) := by
    rw [pow_mul]
    exact lt_of_le_of_lt (hh.trans (Nat.div_le_self _ _))
      (Nat.pow_lt_pow_left (Nat.lt_size_self b) (by decide))
  change H^(2*(2*r)+1) < n
  apply lt_of_lt_of_le (Nat.pow_lt_pow_left size (by omega))
  rw [← pow_mul]
  apply Nat.lt_size.mp
  change r*2*(2*(2*r)+1) < b
  nlinarith

theorem count (hb : 131072 ≤ n.size) (hh : H ≤ n.size^2/12)
    (h : Suitable S H) (link : e.Linked id n S)
    (units : ∀ z ∈ used e S, z.Coprime n) :
    S.card ≤ 2*(used e S).card := by
  by_cases pos : 0 < H
  · by_cases fit : (used e S).card < 2^(2*n.size.size)
    · apply e.sparse h pos link units _ (room hb hh) fit
      exact fun a ha => ⟨mem_union_left _ (mem_image_of_mem _ ha),
        mem_union_right _ (mem_image_of_mem _ ha)⟩
    have sub : S ⊆ Icc 1 H := fun i hi => mem_Icc.mpr ⟨(h.1 _ hi).1.le,(h.1 _ hi).2⟩
    have size := card_le_card sub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at size
    have large : n.size^2 ≤ 2^(2*n.size.size) := by
      rw [mul_comm 2,pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _
    omega
  have z : S = ∅ := eq_empty_of_forall_notMem (fun a ha => by have := h.1 _ ha;omega)
  simp [z]

def residues {I : Type} (n : ℕ) (x : Option I → ℕ) (l : Links I) : Ends ℕ :=
  ⟨fun a => x (l a).1%n,fun a => x (l a).2%n⟩

theorem pairs {I : Type} {x : Option I → ℕ} {l : Links I}
    (hb : 131072 ≤ n.size) (hh : H ≤ n.size^2/12)
    (h : Suitable S H) (link : Access n x S l) (units : ∀ j, (x j).Coprime n) :
    S.card ≤ 2*(used (residues n x l) S).card := by
  apply count hb hh h
  · intro a ha
    exact (Nat.mod_modEq _ _).trans ((link a ha).trans ((Nat.mod_modEq _ _).symm.mul_left _))
  · have un (j) : (x j % n).Coprime n := by
      rw [Nat.coprime_iff_gcd_eq_one,(Nat.mod_modEq _ _).gcd_eq]
      exact (units _).gcd_eq_one
    intro z hz
    rcases mem_union.mp hz with mem|mem
    · obtain ⟨_,_,rfl⟩ := mem_image.mp mem
      exact un _
    · obtain ⟨_,_,rfl⟩ := mem_image.mp mem
      exact un _

end BitRace.ShortSeeds.Atoms.Thin

import BitRace.Replay.RelationVerifier

/-! Existence, not an instruction trace. A concrete solver may use
different labels and arbitrary diagrams, but must pay for finding them. -/
namespace BitRace.Relations
open Finset

variable {p F : ℕ}

def labels (g : ZMod p) (F : ℕ) : Diagram F := fun i => (g ^ i.val).val

theorem key_label (g : ZMod p) {t : ℕ} (h : t ∈ pool F.size (request F)) :
    labels g F (key F t) = (g ^ t).val := by
  rw [labels,key,vertex_val h]

theorem valid_labels (hp : p.Prime) {g : ZMod p} (nz : g ≠ 0) (F : ℕ) :
    (∀ i, labels g F i < p ∧ (labels g F i).Coprime p) ∧
    (∀ s, labels g F (network F s).a * labels g F (network F s).b ≡
      labels g F (network F s).c [MOD p]) := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro i
    refine ⟨ZMod.val_lt _,Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_)⟩
    rw [← ZMod.natCast_eq_zero_iff,labels,ZMod.natCast_zmod_val]
    exact pow_ne_zero _ nz
  · intro s
    have h := (indices (request_size F) s).2.2
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
    simp only [labels,network,ZMod.natCast_zmod_val,← pow_add,h]

theorem witness (hp : p.Prime) {g : ZMod p} (nz : g ≠ 0)
    (ord : orderOf g = F) (size : p < (F+1)^2) :
    verify p F (labels g F) = true := by
  let : Fact p.Prime := ⟨hp⟩
  have div : F ∣ p-1 := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have gt := hp.one_lt
  have pos : 0 < F := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_dvd_iff] at div
    omega
  have le := Nat.le_of_dvd (show 0 < p-1 by omega) div
  obtain ⟨units,rows⟩ := valid_labels hp nz F
  refine decide_eq_true ⟨hp.one_lt,pos,by omega,size,units,rows,?_,?_⟩
  · rw [key_label g (main_mem F),← ord,pow_orderOf_eq_one,ZMod.val_one]
  · intro r hr
    have pr := Nat.prime_of_mem_primeFactors hr
    have dv := (Nat.mem_primeFactors.mp hr).2.1
    have small := Nat.div_lt_self pos pr.one_lt
    have live : 0 < F/r := Nat.div_pos (Nat.le_of_dvd pos dv) pr.pos
    rw [key_label g (sub_mem hr)]
    have gp : 0 < (g ^ (F/r)).val :=
      Nat.pos_of_ne_zero fun h => pow_ne_zero _ nz ((ZMod.val_eq_zero _).mp h)
    refine ⟨gp,hp.coprime_iff_not_dvd.mpr ?_⟩
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub gp,Nat.cast_one,ZMod.natCast_zmod_val,
      sub_eq_zero,← orderOf_dvd_iff_pow_eq_one,ord]
    exact Nat.not_dvd_of_pos_of_lt live small

end BitRace.Relations

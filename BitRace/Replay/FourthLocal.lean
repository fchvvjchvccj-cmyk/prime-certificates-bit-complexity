import BitRace.Replay.FourthCore

/-! Separate local certification from the global order witness. The
fourth-root factor F may be any divisor of the prime predecessor.
Computing its distinct prime factors still has a cost. -/
namespace BitRace.ShortSeeds.Fourth
open BitRace.Relations

variable {n p F : ℕ} {x : Diagram F}

def localTest (n F : ℕ) (x : Diagram F) : Bool :=
  decide (1 < n ∧ 3 ≤ F ∧ F < n ∧ n ≤ F^4 ∧ (∀ i, x i < n) ∧
    x (key F 0) = 1 ∧ x (key F F) = 1 ∧
    (∀ s, x (network F s).a * x (network F s).b ≡ x (network F s).c [MOD n]) ∧
    n.Coprime (∏ r ∈ F.primeFactors, (x (key F (F/r))-1)))


theorem common (ok : localTest n F x = true) : Common n F := by
  obtain ⟨_,le,_,_,_,zero,last,rows,unit⟩ := of_decide_eq_true ok
  have all := propagate (x := x) (n := n) rows le zero last
  have ord : OrderData n F x (network F) (key F 1) := by
    refine ⟨by omega,⟨all,rows⟩,⟨key F F,last,derives (request_size F) (main_mem F) (by omega)⟩,?_⟩
    intro r hr
    have pos := (Nat.mem_primeFactors.mp hr).1.pos
    have dz := (Nat.mem_primeFactors.mp hr).2.1
    have clean := (Nat.coprime_prod_right_iff.mp unit) r hr
    refine ⟨key F (F/r),⟨?_,clean⟩,derives (request_size F) (sub_mem hr)
      (Nat.div_pos (Nat.le_of_dvd (by omega : 0 < F) dz) pos)⟩
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,Nat.zero_sub,Nat.coprime_zero_right] at clean
    omega
  exact fun _ pr dv => congruence ord pr dv

theorem local_witness (hp : p.Prime) (le : 3 ≤ F) (size : p ≤ F^4)
    (div : F ∣ p-1) : ∃ x : Diagram F, localTest p F x = true := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  let y := g^((p-1)/F)
  have ord : orderOf (y:ZMod p) = F := by
    rw [orderOf_units]
    have d : F ∣ orderOf g := by rwa [hg]
    unfold y
    rw [← hg,orderOf_pow_orderOf_div (orderOf_pos g).ne' d]
  have large := hp.one_lt
  have hi := Nat.le_of_dvd (show 0 < p-1 by omega) div
  have nz : (y:ZMod p) ≠ 0 := y.ne_zero
  obtain ⟨units,rows⟩ := valid_labels hp nz F
  refine ⟨labels (y : ZMod p) F,?_⟩
  rw [localTest,decide_eq_true_eq]
  refine ⟨hp.one_lt,le,by omega,size,fun i => (units i).1,?_,?_,rows,?_⟩
  · rw [key_label _ (zero_mem F),pow_zero,ZMod.val_one]
  · rw [key_label _ (main_mem F),← ord,pow_orderOf_eq_one,ZMod.val_one]
  · apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    have pr := Nat.prime_of_mem_primeFactors hr
    have dv := (Nat.mem_primeFactors.mp hr).2.1
    have small := Nat.div_lt_self (by omega : 0 < F) pr.one_lt
    have live : 0 < F/r := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < F) dv) pr.pos
    rw [key_label _ (sub_mem hr)]
    have gp : 0 < ((y:ZMod p) ^ (F/r)).val :=
      Nat.pos_of_ne_zero fun h => pow_ne_zero _ nz ((ZMod.val_eq_zero _).mp h)
    rw [hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,Nat.cast_sub gp,Nat.cast_one,
      ZMod.natCast_zmod_val,sub_eq_zero,← orderOf_dvd_iff_pow_eq_one,ord]
    exact Nat.not_dvd_of_pos_of_lt live small

end BitRace.ShortSeeds.Fourth

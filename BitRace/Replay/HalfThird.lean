import BitRace.Replay.HalfGap

/-! Every cyclic quotient has an interval of length at least a
third of its size disjoint from its relevant translates. -/
namespace BitRace.PowerClass.Shift.Short
open Finset
variable {G : Type} [CommGroup G] [Finite G] [IsCyclic G]

theorem third (G : Type) [CommGroup G] [Finite G] [IsCyclic G] :
    ∃ D T : Finset G, Hits D ∧ Apart D T ∧ D.card ≤ (Nat.card G).primeFactors.card ∧
      3*T.card ≤ 2*Nat.card G := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  let m := Nat.card G
  let l := (m+2)/3
  let v (q : ℕ) := g^jump m q
  let D := m.primeFactors.image v
  have gen : orderOf g=m := hg
  have pos : 0 < m := Nat.card_pos
  have enough : l ≤ m := by unfold l;omega
  have far (a) (ha : a ∈ D) : ∃ j, l ≤ j ∧ j+l ≤ m ∧ a=g^j := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨lower,upper⟩ := jump_size pr dv
    unfold l
    exact ⟨jump m q,by omega,by omega,rfl⟩
  obtain ⟨T,sz,pairs⟩ := gap gen enough D far
  have cover : Hits D := by
    intro x hx
    obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hx)
    have divides : q ∣ m := dv.trans (orderOf_dvd_natCard x)
    have o : orderOf (v q)=q := by
      unfold v
      rw [← gen]
      exact jump_order pr (gen.symm ▸ divides)
    obtain ⟨i,hi,eq⟩ := same_cycle (x:=x) (y:=v q) (by rw [o];exact dv)
    exact ⟨i,hi,mem_image.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨pr,divides,pos.ne'⟩,eq.symm⟩⟩
  refine ⟨D,T,cover,pairs,card_image_le,?_⟩
  change T.card + l = m at sz
  change _ ≤ 2*m
  unfold l at sz
  omega

theorem two_thirds {n m t : ℕ} (large : 3 ≤ n.size) (pos : 0 < m) (small : 3*t ≤ 2*m) :
    n^t < (2^((2*n.size+2)/3))^m := by
  have step : n^(3*t) < (2^((2*n.size+2)/3))^(3*m) := by
    by_cases ht : t=0
    · rw [ht,mul_zero,pow_zero]
      exact one_lt_pow₀ (one_lt_pow₀ (by decide) (by omega)) (by omega)
    refine (Nat.pow_lt_pow_left (Nat.lt_size_self n) (by omega : 3*t ≠ 0)).trans_le ?_
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have left := Nat.mul_le_mul_left n.size small
    have right := Nat.mul_le_mul_right m (by omega : 2*n.size ≤ 3*((2*n.size+2)/3))
    nlinarith
  rw [mul_comm 3 t,mul_comm 3 m,pow_mul,pow_mul] at step
  exact lt_of_not_ge (fun ge => step.not_ge (Nat.pow_le_pow_left ge _))

end BitRace.PowerClass.Shift.Short

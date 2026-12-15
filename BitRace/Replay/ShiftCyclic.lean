import BitRace.Replay.ShiftCore

/-! A cyclic quotient has only one minimal subgroup per
distinct prime divisor of its order. -/
namespace BitRace.PowerClass.Shift
open Finset
variable {G : Type} [Group G] [Finite G] [IsCyclic G]

theorem same_cycle {x y : G} (d : orderOf y ∣ orderOf x) :
    ∃ i < orderOf x, x^i=y := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S := (range (orderOf x)).image (x^·)
  have size : S.card = orderOf x := by
    unfold S
    rw [card_image_of_injOn,card_range]
    intro i hi j hj eq
    exact pow_injOn_Iio_orderOf (x := x) (mem_range.mp hi) (mem_range.mp hj) eq
  have eq : S = univ.filter (fun z => z^orderOf x = 1) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _,by rw [← pow_mul,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]⟩
    · rw [size]
      exact IsCyclic.card_pow_eq_one_le (orderOf_pos x)
  have hit : y ∈ S := by
    rw [eq]
    exact mem_filter.mpr ⟨mem_univ _,orderOf_dvd_iff_pow_eq_one.mp d⟩
  obtain ⟨i,hi,e⟩ := mem_image.mp hit
  exact ⟨i,mem_range.mp hi,e⟩

theorem taps (G : Type) [Group G] [Finite G] [IsCyclic G] :
    ∃ T : Finset G, T.card ≤ (Nat.card G).primeFactors.card ∧
      (∀ a ∈ T, a ≠ 1) ∧ ∀ x : G, x ≠ 1 → ∃ i < orderOf x, x^i ∈ T := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  let v (l : ℕ) := g^(orderOf g/l)
  have size (l : ℕ) (dv : l ∣ Nat.card G) : orderOf (v l) = l := by
    rw [← hg] at dv
    exact orderOf_pow_orderOf_div (orderOf_pos g).ne' dv
  refine ⟨(Nat.card G).primeFactors.image v,card_image_le,?_,?_⟩
  · intro a ha
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hl
    intro eq
    exact pr.ne_one ((size l dv).symm.trans (orderOf_eq_one_iff.mpr eq))
  · intro x hx
    obtain ⟨l,pr,dv⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hx)
    have divides := dv.trans (orderOf_dvd_natCard x)
    obtain ⟨i,hi,eq⟩ := same_cycle (x:=x) (y:=v l) (by rw [size l divides];exact dv)
    exact ⟨i,hi,mem_image.mpr ⟨l,Nat.mem_primeFactors.mpr
      ⟨pr,divides,Nat.card_pos.ne'⟩,eq.symm⟩⟩

end BitRace.PowerClass.Shift

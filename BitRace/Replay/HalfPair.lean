import BitRace.ShiftRace

/-! Cover pairs (x,a*x) with at most half the elements of
a quotient when a is a nontrivial involution. -/
namespace BitRace.PowerClass.Shift.Short
open Finset
variable {G : Type} [CommGroup G] [Finite G] {a : G}

theorem paired (ord : orderOf a = 2) :
    ∃ T : Finset G, T.card * 2 = Nat.card G ∧
      ∀ x : G, x ∈ T ∨ a*x ∈ T := by
  classical
  let N := Subgroup.zpowers a
  let π := QuotientGroup.mk' N
  let : Fintype (G ⧸ N) := Fintype.ofFinite _
  choose rep hit using QuotientGroup.mk'_surjective N
  let T := univ.image rep
  have inj : Function.Injective rep := Function.LeftInverse.injective (g:=π) hit
  refine ⟨T,?_,?_⟩
  · have c := N.index_mul_card
    rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card (α:=G ⧸ N)] at c
    rw [show Nat.card N=2 from (Nat.card_zpowers a).trans ord] at c
    rw [show T=univ.image rep from rfl,card_image_of_injective _ inj,card_univ]
    exact c
  · intro x
    have inside : rep (π x) ∈ T := mem_image_of_mem _ (mem_univ _)
    have mem : rep (π x) / x ∈ N :=
      QuotientGroup.eq_iff_div_mem.mp (hit (π x))
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp mem)
    have lt := mem_range.mp hj
    rw [ord] at lt
    have eq : a^j*x = rep (π x) := by rw [e,div_mul_cancel]
    rcases (show j=0 ∨ j=1 by omega) with zero|one
    · rw [zero,pow_zero,one_mul] at eq
      exact Or.inl (eq.symm ▸ inside)
    · rw [one,pow_one] at eq
      exact Or.inr (eq.symm ▸ inside)

theorem volume {n : ℕ} {T : Finset G} (eq : T.card*2=Nat.card G) :
    n^T.card < (n.sqrt+1)^Nat.card G := by
  have pos : 0 < T.card := by
    have := Nat.card_pos (α:=G)
    omega
  rw [← eq,mul_comm T.card,pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_succ_sqrt' n) pos.ne'

theorem width {n : ℕ} {k : ℤ} (short : k.natAbs ≤ n.sqrt) :
    k.natAbs.size ≤ (n.size+1)/2 := by
  apply Nat.size_le.mpr
  refine lt_of_le_of_lt short (Nat.sqrt_lt.mpr ?_)
  rw [← pow_add]
  exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end BitRace.PowerClass.Shift.Short

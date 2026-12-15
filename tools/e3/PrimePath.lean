import BitRace.EF.Criterion.PairRate
import BitRace.Replay.Composite.PrefixTrace
import BitRace.Replay.Composite.PrefixBudget

/-! 高位优先时的实际成功质量。只对没被删除且应当通过的短字要求后端成功。 -/
namespace BitRace.Replay.Composite.ShortWord.Monotone

open Finset BitRace.EF.Criterion
open BitRace.EF.Criterion.LargeOrder

variable {p w d i j : ℕ}

theorem inject (hi : i < 2^w) (hj : j < 2^w)
    (h : Prefix.high w w i = Prefix.high w w j) : i = j := by
  induction w generalizing i j with
  | zero => simp at hi hj; omega
  | succ w ih =>
    rw [Prefix.high,Prefix.high,List.cons.injEq,Nat.add_sub_cancel] at h
    have ht : 0 < 2^w := by positivity
    have hh := ih (Nat.mod_lt _ ht) (Nat.mod_lt _ ht) h.2
    have he : 2^w ≤ i ↔ 2^w ≤ j := by simpa using h.1
    rw [pow_succ] at hi hj
    by_cases hl : 2^w ≤ i
    · have hr := he.mp hl
      rw [Nat.mod_eq_sub_mod hl,Nat.mod_eq_sub_mod hr,
        Nat.mod_eq_of_lt (by omega : i-2^w < 2^w),Nat.mod_eq_of_lt (by omega : j-2^w < 2^w)] at hh
      omega
    · rw [Nat.mod_eq_of_lt (by omega : i < 2^w),Nat.mod_eq_of_lt (by omega : j < 2^w)] at hh
      exact hh

noncomputable def removed (w d : ℕ) : Finset (Word w) := by
  classical
  exact univ.filter (fun i => banned (Prefix.high d w i.val))

theorem removed_le (hd : d ≤ w) :
    (removed w d).card ≤ (d+1)*2^(w-d) := by
  classical
  let interval (l : ℕ) : Finset ℕ := Ico (2^(w-l)-2^(w-d)) (2^(w-l))
  have h : Set.MapsTo (fun i : Word w => i.val) (↑(removed w d)) (↑((range (d+1)).biUnion interval)) := by
    intro i hi
    obtain ⟨l,r,he⟩ := (show banned (Prefix.high d w i.val) from (mem_filter.mp hi).2)
    have ht := congrArg List.length he
    rw [length,List.length_append,List.length_replicate,List.length_replicate] at ht
    subst d
    have hh := Spaced.near hd i.isLt he
    exact mem_biUnion.mpr ⟨l,mem_range.mpr (by omega),mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hh.2,hh.1⟩⟩
  apply (card_le_card_of_injOn _ h Fin.val_injective.injOn).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ range (d+1), 2^(w-d) := by
      apply sum_le_sum
      intro l _
      unfold interval
      rw [Nat.card_Ico]
      exact (show ∀ a b : ℕ, a-(a-b) ≤ b by intros; omega) _ _
    _ = _ := by simp

def code (w : ℕ) (i : Word w) := Prefix.high w w i.val

theorem prime_rate (hp : p.Prime) (hb : 2048 ≤ p.size) (hw : w = width p.size) (hd : d ≤ w)
    (T : Tree) (hr : ∀ i : Word w, ¬ banned (Prefix.high d w i.val) →
      Pass p (i.val+1) → T.accept (code w i) = true) :
    1 - 1/(8*(p.size:ℚ)) - (d+1:ℚ)/2^d ≤ T.mass := by
  classical
  let bad := misses p w ∪ removed w d
  have he : Function.Injective (code w) := fun i j h => Fin.ext (inject i.isLt j.isLt h)
  have hh : bad.card ≤ 2^w := by simpa using card_le_univ bad
  have hz : (∑ z ∈ badᶜ.image (code w), weight z) = 1 - (bad.card:ℚ) / 2^w := by
    rw [sum_image he.injOn]
    simp only [weight, code, length, sum_const, card_compl, nsmul_eq_mul, Fintype.card_fin,
      Nat.cast_sub hh, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have h₁ : ((misses p w).card:ℚ)/2^w ≤ 1/(8*(p.size:ℚ)) := by
    have ht : (0:ℚ) < p.size := by exact_mod_cast (show 0 < p.size by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast Tuples.rate_words hp hb hw
  have h₂ : ((removed w d).card:ℚ)/2^w ≤ (d+1:ℚ)/2^d := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh' := Nat.mul_le_mul_right (2^d) (removed_le hd)
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hd] at hh'
    exact_mod_cast hh'
  have h₃ : (bad.card:ℚ) ≤ (misses p w).card + ((removed w d).card:ℚ) := by
    exact_mod_cast card_union_le (misses p w) (removed w d)
  have h₄ := div_le_div_of_nonneg_right h₃ (show (0:ℚ) ≤ 2^w by positivity)
  rw [add_div] at h₄
  refine le_trans (b := 1 - (bad.card:ℚ)/2^w) (by linarith) ?_
  rw [← hz,Tree.mass]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold weight; positivity)
  intro z hz'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz'
  have hg := not_or.mp (mt mem_union.mpr (mem_compl.mp hi))
  have ha := hr i (fun h => hg.2 (mem_filter.mpr ⟨mem_univ _,h⟩))
    (by by_contra h; exact hg.1 (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact mem_filter.mpr ⟨Tree.accepted_leaf ha,ha⟩

#print axioms inject
#print axioms removed_le
#print axioms prime_rate

end BitRace.Replay.Composite.ShortWord.Monotone

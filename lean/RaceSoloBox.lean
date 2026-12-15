import RaceSoloReplay

/-! 稠密模平方到乘法的有限组合步骤。仅涉及点集和数值，不假定机器可以无代价地提取子调用。 -/
namespace BitRace.PlusTrace.Solo.Box
open Finset
variable {S : Finset ℕ} {L : ℕ}

def shift (S : Finset ℕ) (d : ℕ) := S.filter fun a => a+d ∈ S

theorem diffs (hs : S ⊆ range L) :
    S.card^2 ≤ 2*∑ d ∈ range L, (shift S d).card := by
  let f := fun a b : ℕ => if a≤b then (1:ℕ) else 0
  have he : (∑ a ∈ S, ∑ b ∈ S, f a b) ≤ ∑ d ∈ range L, (shift S d).card := by
    simp only [shift,card_filter]
    rw [sum_comm (s:=range L)]
    apply sum_le_sum
    intro a _
    unfold f
    rw [←card_filter,←card_filter]
    apply card_le_card_of_injOn (fun b => b-a)
    · intro b hb
      obtain ⟨hb,hle⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp (hs hb))),
        by rwa [Nat.add_sub_of_le hle]⟩
    · intro b hb c hc he
      have := (mem_filter.mp hb).2
      have := (mem_filter.mp hc).2
      change b-a=c-a at he
      omega
  have hh : (∑ a ∈ S, ∑ b ∈ S, 1) ≤ ∑ a ∈ S, ∑ b ∈ S, (f a b+f b a) := by
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    unfold f
    split <;> split <;> omega
  simp only [sum_const,smul_eq_mul,mul_one,sum_add_distrib] at hh
  have hx : (∑ a ∈ S, ∑ b ∈ S, f b a) = ∑ a ∈ S, ∑ b ∈ S, f a b := sum_comm
  rw [hx] at hh
  rw [sq];omega

def hits (S : Finset ℕ) (L t : ℕ) :=
  (range L ×ˢ range L).filter fun v => t ∈ shift (shift S v.1) v.2

theorem count (S : Finset ℕ) (L : ℕ) :
    (∑ t ∈ S, (hits S L t).card) =
    ∑ x ∈ range L, ∑ y ∈ range L, (shift (shift S x) y).card := by
  simp only [hits,card_filter,sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [←card_filter]
  have hh : shift (shift S x) y ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
  exact congrArg Finset.card (by ext t;simp only [mem_filter,and_iff_right_iff_imp];exact fun h => hh h)

theorem dense (hs : S ⊆ range L) (hn : S.Nonempty) :
    ∃ t ∈ S, S.card^3 ≤ 8*L*(hits S L t).card := by
  obtain ⟨t,ht,hm⟩ := exists_max_image S (fun i => (hits S L i).card) hn
  refine ⟨t,ht,?_⟩
  have ha := sum_le_card_nsmul S _ _ hm
  rw [smul_eq_mul,count] at ha
  have hb := sum_le_sum (s:=range L) fun x _ =>
    diffs (S:=shift S x) ((filter_subset _ _).trans hs)
  rw [← mul_sum] at hb
  have hc := sum_mul_sq_le_sq_mul_sq (range L) (fun _ => 1) (fun x => (shift S x).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,card_range] at hc
  have hd := Nat.pow_le_pow_left (diffs hs) 2
  rw [mul_pow] at hd
  have hu := Nat.mul_le_mul_left L (hb.trans (Nat.mul_le_mul_left 2 ha))
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hn)
  nlinarith only [hd,hc,hu]

theorem recover {p t x y : ℕ} [NeZero p] (h : 2*x*y<p) :
    (((((t:ZMod p)+x+y)^2-((t:ZMod p)+x)^2-((t:ZMod p)+y)^2+t^2).val)/2)=x*y := by
  have he : ((t:ZMod p)+x+y)^2-((t:ZMod p)+x)^2-((t:ZMod p)+y)^2+t^2 =
      ((2*x*y:ℕ):ZMod p) := by push_cast;ring
  rw [he,ZMod.val_natCast,Nat.mod_eq_of_lt h,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]

end BitRace.PlusTrace.Solo.Box

import tools.e3.SharpMass

/-! 从空筛开始按位长递归。大段耗六位精度，小段耗十二位。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}

def budget (l : ℕ) := 12*(l-1)+6*(l-1).size+12*min l 64+6*min (l-1).size 7

theorem empty (hl : 1 ≤ l) : Accurate y L ∅ l (budget l) := by
  intro d t hd _ room
  have le : d*2^t ≤ L := by
    apply le_trans _ room
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_left t hl).trans (Nat.le_add_left _ _)))
  rw [err,density,prod_empty,mul_one]
  exact (mul_le_mul_of_nonneg_left (start hd) (by positivity : (0:ℝ) ≤ 2^t)).trans
    (by rw [mul_comm];exact_mod_cast le)

theorem join (hl : 2 ≤ l) (h : ∀ q ∈ S, Nat.Prime q)
    (k : Band T (2^l)) (dis : Disjoint S T)
    (prev : Accurate y L S ((l+1)/2) (budget ((l+1)/2))) :
    Accurate y L (S ∪ T) l (budget l) := by
  intro d t hd good room
  let B := budget ((l+1)/2)
  have stronger : Accurate y L S l B := by
    intro a b pos g bound
    apply prev a b pos g
    apply le_trans _ bound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : (l+1)/2 ≤ l)) _))
  suffices take : ∀ j : ℕ, B+l*(t+j) ≤ budget l+l*t →
      2*loss T ≤ 2^j*density T → 2^t*err y L (S ∪ T) d ≤ L*density (S ∪ T) by
    have sz : ((l+1)/2-1).size ≤ (l-1).size-1 := by
      apply Nat.size_le.mpr
      have z := Nat.lt_size_self (l-1)
      have hp := Nat.size_pos.mpr (by omega : 0 < l-1)
      rw [show (l-1).size = (l-1).size-1+1 by omega,pow_succ] at z
      omega
    have hp := Nat.size_pos.mpr (by omega : 0 < l-1)
    by_cases big : 64 ≤ l
    · apply take 6
      · unfold B budget;rw [mul_add];omega
      · linarith only [sharp_loss k big]
    · have sm := Nat.size_le.mpr (by norm_num;omega : l-1 < 2^7)
      apply take 12
      · unfold B budget;rw [mul_add];omega
      · linarith only [loss_bound k (one_lt_pow₀ (by decide) (by omega))]
  intro j space b
  have sp : d*2^(B+l*(t+j)) ≤ L := by
    apply le_trans _ room
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by decide) space
  have a := block stronger h k dis hd good sp
  have c := mul_le_mul_of_nonneg_right b
    (mul_nonneg (Nat.cast_nonneg L) (density_pos h).le)
  rw [pow_add] at a
  rw [show density (S ∪ T) = density S*density T from prod_union dis]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^j)
  linarith only [a,c]

theorem precise (hl : 1 ≤ l) (h : ∀ q ∈ S, Nat.Prime q ∧ q < 2^l) :
    Accurate y L S l (budget l) := by
  induction l using Nat.strong_induction_on generalizing S with
  | ind l ih =>
    by_cases low : l=1
    · have eq : S = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro q hq
        obtain ⟨p,lt⟩ := h q hq
        rw [low,pow_one] at lt
        exact lt.not_ge p.two_le)
      rw [eq]
      exact empty hl
    let m := (l+1)/2
    let A := S.filter (fun q => q < 2^m)
    have sub : A ⊆ S := filter_subset _ _
    have ha : ∀ q ∈ A, Nat.Prime q ∧ q < 2^m := fun q a =>
      ⟨(h q (sub a)).1,(mem_filter.mp a).2⟩
    have hb : Band (S \ A) (2^l) := by
      intro q b
      obtain ⟨hq,no⟩ := mem_sdiff.mp b
      have le : 2^m ≤ q := le_of_not_gt fun lt => no (mem_filter.mpr ⟨hq,lt⟩)
      refine ⟨(h q hq).1,(h q hq).2,?_⟩
      have := Nat.pow_le_pow_left le 2
      rw [← pow_mul] at this
      exact (Nat.pow_le_pow_right (by decide) (by unfold m;omega)).trans this
    have prev := ih m (by unfold m;omega) (by unfold m;omega) ha
    have j := join (by omega : 2 ≤ l) (fun q a => (ha q a).1) hb
      (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a) prev
    rw [union_sdiff_of_subset sub] at j
    exact j

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval

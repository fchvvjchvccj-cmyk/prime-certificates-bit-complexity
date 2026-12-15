import RaceDuoWord

/-! 真实全叶费用拆成每次必付的 F 和进入后端才付的 W。
    所有字的生成写出、停机和失败尝试均须计入。 -/
namespace BitRace.PlusTrace.Duo
open Finset Replay
namespace Uniform
variable {p F W : ℕ} {t : Tree} (h : Uniform p t)
include h

omit h in
theorem paid (hcost : ∀ z ∈ t.leaves, t.cost z ≤ F+
    if openWord p (read z) then W else 0) :
    (∑ z ∈ t.leaves, t.cost z) ≤ t.leaves.card*F+(deep p t).card*W := by
  refine (sum_le_sum hcost).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  exact le_rfl

theorem cancel (b : ℕ) :
    t.Pays b ↔ (∑ z ∈ t.leaves, t.cost z) < CM.U b * t.good.card := by
  let w : ℚ := 1/2^width p
  have hw : 0<w := by unfold w;positivity
  have hz (z : Bits) (hl : z ∈ t.leaves) : weight z=w := by rw [weight,(h.len _).mp hl]
  have hg : t.mass=t.good.card*w := by
    unfold Tree.mass
    calc
      _ = ∑ _ ∈ t.good, w := sum_congr rfl fun z h => hz z (mem_filter.mp h).1
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hc : (∑ z ∈ t.leaves, weight z * (t.cost z : ℚ)) =
      w * ((∑ z ∈ t.leaves, t.cost z : ℕ) : ℚ) := by
    rw [Nat.cast_sum,mul_sum]
    exact sum_congr rfl fun z hl => by rw [hz z hl]
  rw [Tree.Pays,hg,hc,← mul_assoc,mul_comm _ w,mul_lt_mul_iff_right₀ hw]
  norm_cast

variable [Fact p.Prime]

theorem profit (hb : 96 ≤ p.size)
    (hcost : ∀ z ∈ t.leaves, t.cost z ≤ F+if openWord p (read z) then W else 0)
    (limit : 128*p.size*F + (24*p.size+3)*W < 24*p.size*CM.U p.size) :
    t.Pays p.size := by
  have hw : width p=p.size := by unfold width;omega
  have hg := h.good (by omega : 36 ≤ p.size)
  have hs := fullRate (by omega : 36 ≤ p.size)
  have hl := lateRate hb
  have ht : 3*t.leaves.card ≤ 16*t.good.card := by rw [h.card,hw];omega
  have hd : 8*p.size*(deep p t).card ≤ (8*p.size+1)*t.good.card := by
    have he := Nat.mul_le_mul_left (8*p.size) (h.back (by omega))
    have hu := Nat.mul_le_mul_left (8*p.size) hg
    rw [mul_add] at he
    rw [add_mul,one_mul]
    omega
  have hp : 0<t.good.card := by
    have : 0<2^p.size := by positivity
    omega
  have hi := Nat.mul_lt_mul_of_pos_right limit hp
  have hf := Nat.mul_le_mul_right (8*p.size*F) ht
  have hj := Nat.mul_le_mul_right (3*W) hd
  apply (h.cancel _).mpr
  apply lt_of_le_of_lt (paid hcost)
  apply Nat.lt_of_mul_lt_mul_left (a := 24*p.size)
  nlinarith only [hi,hf,hj]

end Uniform

theorem frozen {S : Type} [Fintype S] (P : Plan S)
    (spec : ∀ n, Uniform n (P.tree n))
    (F W : ℕ → ℕ) (m : ℕ) (hm : 96 ≤ m)
    (verify : ∀ n : ℕ, m ≤ n.size → ∀ z ∈ (P.tree n).leaves,
      (P.tree n).time z + 1 < CM.V n.size)
    (cost : ∀ p : ℕ, p.Prime → m ≤ p.size → ∀ z ∈ (P.tree p).leaves,
      (P.tree p).cost z ≤ F p+if openWord p (read z) then W p else 0)
    (limit : ∀ p : ℕ, p.Prime → m ≤ p.size →
      128*p.size*F p + (24*p.size+3)*W p < 24*p.size*CM.U p.size) : D3.Frozen := by
  apply frozen_of_replay P _ (E := m) (F := m)
  · intro b hb n hn
    subst b;exact verify n hb
  · intro b hb p hp hs
    subst b
    let : Fact p.Prime := ⟨hp⟩
    exact (spec p).profit (hm.trans hb) (cost p hp hb) (limit p hp hb)
  · constructor
    · intro p hp
      obtain ⟨a,ha,he⟩ := complete hp
      obtain ⟨z,hz,hr⟩ := encode ha
      exact ⟨z,((spec p).accepts z).mpr ⟨hz,by rw [hr,he]⟩⟩
    · intro n z h
      obtain ⟨hl,he⟩ := ((spec n).accepts z).mp h
      exact ⟨safe he,by unfold width at hl;omega,by unfold width at hl;unfold budget;nlinarith [show z.length≤n.size+1 by omega]⟩

end BitRace.PlusTrace.Duo

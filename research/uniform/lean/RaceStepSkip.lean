import RaceStepBinary

/-! 每个成功字可以保留不同的阶段。只对具有两个实际读出端点的区间收费。 -/
namespace BitRace.PlusTrace.Step
open Replay Finset

variable {p : ℕ} {S : Type} {P : Plan S} {l : Layout p} {s : Schedule p} {z : Bits}

structure Segments (P : Plan S) (p : ℕ) (l : Layout p) (s : Schedule p) (z : Bits) where
  stamp : ℕ → ℕ
  omitAt : Finset ℕ
  last : stamp (rounds p.size) ≤ (P.tree p).time z
  ordered : ∀ i < rounds p.size, stamp i ≤ stamp (i+1)
  link : ∀ i < rounds p.size, i ∉ omitAt →
    let a := track P p z (stamp i)
    let b := track P p z (stamp (i+1))
    a.1.length=b.1.length ∧ a.2.length=b.2.length ∧
      l.value b - l.value a = s.factor (i+1)*base p z^s.exp (i+1)-s.factor i*base p z^s.exp i

theorem partialCost (H : Segments P p l s z) (hg : z ∈ (P.tree p).good)
    (hr : z ∉ rare (P.tree p) l s) :
    rounds p.size ^ 2 ≤ (P.tree p).time z + 2*rounds p.size*H.omitAt.card := by
  let k := rounds p.size
  let count := fun i => ((range i) ∩ H.omitAt).card
  have h : ∀ i ≤ k, 2*k*i ≤ H.stamp i+i^2+2*k*count i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hx : i≤k := by omega
      have ho := H.ordered i hi
      by_cases hm : i ∈ H.omitAt
      · have he : count (i+1)=count i+1 := by
          unfold count
          rw [range_add_one,insert_inter_of_mem hm,card_insert_of_notMem (by simp)]
        rw [he]
        nlinarith only [ih hx,ho,Nat.zero_le (i^2)]
      have he : count (i+1)=count i := by
        unfold count
        rw [range_add_one,insert_inter_of_notMem hm]
      have hh : H.stamp i+2*(k-i) < H.stamp (i+1) := by
        by_contra! ht
        have hc := interval P p z (H.stamp i) (H.stamp (i+1)-H.stamp i)
        rw [Nat.add_sub_of_le ho] at hc
        obtain ⟨ha,hb,hval⟩ := H.link i hi hm
        have hd := limited l hc ha hb (show H.stamp (i+1)-H.stamp i ≤ 2*(k-i) by omega)
        rw [hval] at hd
        exact hr (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hg,hd⟩⟩)
      rw [he]
      nlinarith only [ih hx,hh,Nat.sub_add_cancel hx]
  have hc : count k ≤ H.omitAt.card := card_le_card inter_subset_right
  apply le_trans _ (Nat.add_le_add H.last (Nat.mul_le_mul_left (2*k) hc))
  change k^2 ≤ H.stamp k+2*k*count k
  nlinarith only [h k le_rfl]

theorem required {b t m : ℕ} (hb : 1024≤b) (fast : t≤CM.U b)
    (work : rounds b ^ 2 ≤ t+2*rounds b*m) :
    b ≤ 6*m+12*b.size+96 := by
  have ht := CM.U_upper b
  have hl := (margin hb).1
  have hk : b = rounds b+(2*b.size+12) := by unfold rounds;omega
  have hm := Nat.mul_le_mul_right m (show rounds b ≤ b by unfold rounds;omega)
  have ha : b^2 ≤ rounds b^2+2*b*(2*b.size+12) := by
    have he := congrArg (fun x : ℕ => x^2) hk
    have hf := congrArg (fun x : ℕ => x*(2*b.size+12)) hk
    nlinarith only [he,hf,Nat.zero_le ((2*b.size+12)^2)]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<b)
  nlinarith only [ha,ht,fast,work,hm]

theorem bypass (hp : p.Prime) (hb : 1024≤p.size) (hw : Fold.pick p=p.size-1)
    (spec : Fold.Uniform p (P.tree p)) (l : Layout p) (s : Schedule p)
    (ok : ∀ z ∈ (P.tree p).good, (P.tree p).time z+1 < CM.V p.size) :
    ∃ A ⊆ (P.tree p).good, 31*(P.tree p).good.card ≤ 32*A.card ∧
      ∀ z ∈ A, ∀ H : Segments P p l s z,
        p.size ≤ 6*H.omitAt.card + 12*p.size.size + 96 := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨_,sdiff_subset,most hb hw spec l s,?_⟩
  intro z hz H
  obtain ⟨hg,hr⟩ := mem_sdiff.mp hz
  have h := (ok z hg).trans_le (CM.V_le_U _)
  exact required hb (by omega : (P.tree p).time z≤CM.U p.size) (partialCost H hg hr)

end BitRace.PlusTrace.Step

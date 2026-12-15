import RaceStepRoots

/-! 每条成功路径可以自行选取时刻。只要求阶段边界可读，不假定内部使用何种算术。 -/
namespace BitRace.PlusTrace.Step
open Replay Finset

def rounds (b : ℕ) := b-(2*b.size+12)

structure Schedule (p : ℕ) where
  exp : ℕ → ℕ
  factor : ℕ → ZMod p
  unit : ∀ i, factor i ≠ 0
  inc : ∀ i < rounds p.size, exp i < exp (i+1)
  cap : ∀ i < rounds p.size, exp (i+1) ≤ 2^(i+3)

variable {p : ℕ} {S : Type} {P : Plan S} {t : Tree}

structure Stored (P : Plan S) (p : ℕ) (l : Layout p) (s : Schedule p) where
  atTime : Bits → ℕ → ℕ
  shift : Bits → ZMod p
  last : ∀ z ∈ (P.tree p).good, atTime z (rounds p.size) ≤ (P.tree p).time z
  ordered : ∀ z ∈ (P.tree p).good, ∀ i < rounds p.size, atTime z i ≤ atTime z (i+1)
  stable : ∀ z ∈ (P.tree p).good, ∀ i < rounds p.size,
    let a := track P p z (atTime z i)
    let b := track P p z (atTime z (i+1))
    a.1.length=b.1.length ∧ a.2.length=b.2.length
  value : ∀ z ∈ (P.tree p).good, ∀ i ≤ rounds p.size,
    l.value (track P p z (atTime z i)) = s.factor i*base p z^s.exp i + shift z

def near (t : Tree) (l : Layout p) (s : Schedule p) (i : ℕ) :=
  t.good.filter fun z => s.factor (i+1)*base p z^s.exp (i+1)-s.factor i*base p z^s.exp i
    ∈ deltas l (rounds p.size-i)

def rare (t : Tree) (l : Layout p) (s : Schedule p) :=
  (range (rounds p.size)).biUnion (near t l s)

variable {l : Layout p} {s : Schedule p} {z : Bits}

theorem payment (H : Stored P p l s) (hg : z ∈ (P.tree p).good)
    (hr : z ∉ rare (P.tree p) l s) (i : ℕ) (hi : i < rounds p.size) :
    H.atTime z i+2*(rounds p.size-i) < H.atTime z (i+1) := by
  by_contra! h
  have h₀ := H.ordered z hg i hi
  have hc := interval P p z (H.atTime z i) (H.atTime z (i+1)-H.atTime z i)
  rw [Nat.add_sub_of_le h₀] at hc
  obtain ⟨ha,hb⟩ := H.stable z hg i hi
  have he := limited l hc ha hb (show H.atTime z (i+1)-H.atTime z i ≤ 2*(rounds p.size-i)
    from by omega)
  rw [H.value z hg _ hi.le,H.value z hg _ hi,add_sub_add_right_eq_sub] at he
  exact hr (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hg,he⟩⟩)

theorem path_bound (H : Stored P p l s) (hg : z ∈ (P.tree p).good)
    (hr : z ∉ rare (P.tree p) l s) :
    rounds p.size ^ 2 ≤ (P.tree p).time z := by
  let k := rounds p.size
  have h : ∀ i ≤ k, 2*k*i ≤ H.atTime z i+i^2 := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hh : H.atTime z i+2*(k-i) < H.atTime z (i+1) := payment H hg hr i hi
      have hx : i≤k := by omega
      nlinarith only [ih hx,hh,Nat.sub_add_cancel hx]
  apply le_trans _ (H.last z hg)
  change k^2 ≤ H.atTime z k
  nlinarith only [h k le_rfl]

end BitRace.PlusTrace.Step

import BitRace.EF.Criterion.SharedBudget

/-! 已认证素因子表到平衡树。按表长平分，允许重数和任意排列。
    构树、访问与保存子积另行付费。 -/

namespace BitRace.EF.Criterion.Shared

open LargeOrder

def build : ℕ → List ℕ → Block
  | 0,l => .atom (l.headD 1)
  | d+1,l =>
    if l.length ≤ 1 then .atom (l.headD 1) else
      .fork (build d (l.take (l.length/2))) (build d (l.drop (l.length/2)))

variable {n x d : ℕ} {l : List ℕ}

structure Layout (l : List ℕ) (d : ℕ) (T : Block) : Prop where
  proven : valid T
  value : mass T = l.prod
  count : nodes T = l.length
  height : depth T ≤ d

theorem one_layout (h : ∀ q ∈ l, Nat.Prime q) (hl : l.length = 1) (d : ℕ) :
    Layout l d (.atom (l.headD 1)) := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
  exact ⟨h x List.mem_cons_self,by simp [mass],rfl,Nat.zero_le _⟩

theorem build_spec (h : ∀ q ∈ l, Nat.Prime q) (hl : 0 < l.length)
    (hd : l.length ≤ 2^d) : Layout l d (build d l) := by
  induction d generalizing l with
  | zero =>
    rw [pow_zero] at hd
    exact one_layout h (by omega) _
  | succ d ih =>
    rw [build]
    split
    · exact one_layout h (by omega) _
    rw [pow_succ] at hd
    let i := l.length/2
    have h₁ : Layout (l.take i) d (build d (l.take i)) := by
      apply ih (fun q hq => h q (List.mem_of_mem_take hq))
      · rw [List.length_take]; unfold i; omega
      · rw [List.length_take]; unfold i; omega
    have h₂ : Layout (l.drop i) d (build d (l.drop i)) := by
      apply ih (fun q hq => h q (List.mem_of_mem_drop hq))
      · rw [List.length_drop]; unfold i; omega
      · rw [List.length_drop]; unfold i; omega
    refine ⟨⟨h₁.proven,h₂.proven⟩,?_,?_,?_⟩
    · rw [mass,h₁.value,h₂.value,← List.prod_append,List.take_append_drop]
    · rw [nodes,h₁.count,h₂.count,← List.length_append,List.take_append_drop]
    · rw [depth,Nat.add_comm]
      exact Nat.add_le_add_right (max_le h₁.height h₂.height) 1

def plan (l : List ℕ) := build l.length.size l

theorem planned (hc : Certified n l) (hn : 2 < n) : Layout l l.length.size (plan l) := by
  refine build_spec hc.2 ?_ (Nat.lt_size_self _).le
  by_contra! h
  have he := List.length_eq_zero_iff.mp (by omega : l.length = 0)
  have hv := hc.1
  rw [he,List.prod_nil] at hv
  omega

theorem plan_spec (hc : Certified n l) (hn : 2 < n) (x : ℕ) :
    let T := plan l
    let v := solve n x false T
    check n x T = LargeOrder.test n x ∧
    v.powers ≤ 2*(n-1).log2*(l.length.size+1) ∧
    v.products + 1 ≤ l.length ∧ l.length ≤ (n-1).log2 ∧
    (check n x T = true → n.size ≤ 3*v.powers) := by
  have hp := planned hc hn
  have he := hp.value.trans hc.1
  refine ⟨equivalent hp.proven he,?_,?_,?_,success_cost hp.proven⟩
  · have hu := upper hp.proven n x false
    rw [he] at hu
    exact hu.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hp.height 1))
  · exact (combine_bound _ _ _ _).trans hp.count.le
  · have hh := count_nodes hp.proven
    rwa [he,hp.count] at hh

end BitRace.EF.Criterion.Shared

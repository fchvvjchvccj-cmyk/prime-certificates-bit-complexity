import RaceJacobiHard

/-! 在现有分流下可达的交换与长零串。中间结果写回再读的
    不相交位置由具体实现提供，原地弹栈没有这种义务。 -/

namespace BitRace.PlusTrace.Strip

open Prefix Route Finset Replay EF.Criterion.Sweep

variable {L k n u e j t : ℕ}

theorem Hard.first (h : Hard L k n u e j) :
    let a := top n j
    pick n = locate n ∧ n%8=7 ∧ 1 < (n-1).size-1 ∧
    Odd a ∧ 1<a ∧ a<n ∧ n-a=2^(e-j)*(u*rep j) ∧ Odd (u*rep j) := by
  have := h.large
  have := h.limits
  have := h.mid
  have := h.residue
  exact ⟨by simp [pick,show n%24 ≠ 7 by omega],by omega,by omega,
    gap h.split h.odd (by omega) (by omega)⟩

def field (u e j i : ℕ) := 2^(e-j-(i+1))*(u*rep j)

theorem Hard.length (h : Hard L k n u e j) (i : ℕ) :
    (value (k-1) i).size ≤ (field u e j i).size := by
  have := h.limits
  have hu : 0 < u := by obtain ⟨r,hr⟩ := h.odd;omega
  apply Nat.size_le_size
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact le_trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by omega : k-1 ≤ j)) 1) (Nat.le_mul_of_pos_left _ hu)

def Written (k u e j t : ℕ) : Prop :=
  ∃ slots : ℕ → Finset (Fin t),
    (↑(range (k-1)) : Set ℕ).PairwiseDisjoint slots ∧
    ∀ i ∈ range (k-1), 2*(field u e j i).size ≤ (slots i).card

theorem Hard.lower (h : Hard L k n u e j) (paid : Written k u e j t) :
    3*(k-1)^2+(k-1) ≤ t ∧ CM.V n.size < t ∧ CM.U n.size < t := by
  obtain ⟨slots,hs,hp⟩ := paid
  have hm : Materialized (k-1) t :=
    ⟨slots,hs,fun i hi => (Nat.mul_le_mul_left 2 (h.length i)).trans (hp i hi)⟩
  have hk := h.large
  have hb := h.width
  have hd := necessary (by omega) hm
  have hw : 100*n.size ≤ 203*(k-1) := by omega
  have he : CM.U n.size < t := by
    have hh := Nat.pow_le_pow_left hw 2
    have ha : 199 ≤ k-1 := by omega
    generalize k-1 = a at *
    nlinarith [CM.U_upper n.size,Nat.mul_le_mul_right a ha]
  exact ⟨hd,(CM.V_le_U _).trans_lt he,he⟩

theorem Hard.fast (h : Hard L k n u e j) {S : Type} {M : S → Cmd S} {q : Bool → S}
    {x a b : Bits} {d : Bool} {tree : Tree}
    (hc : Runs M (q (walk (minus (top n j)) d (e-j))) x ((u*rep j).bits ++ a) b tree) :
    Runs (table M q) (.inl (.read (minus (top n j)) d)) x
      ((n-top n j).bits ++ a) b (timed (e-j+2) tree) := by
  obtain ⟨_,_,_,_,_,_,he,ho⟩ := h.first
  rw [he]
  exact run ho hc

/-- 即使去掉所有雅可比费用，现有逐次蒙哥马利平方仍会错过时限。
    同时给出本族经过实际分流后的尾段拒绝等式。 -/
theorem Hard.tailCost (h : Hard L k n u e j) {K N : ℕ} (hk : 0 < K)
    (hR : 4*n ≤ (2^K)^N) (hw : 3*K+120 ≤ 20*n.size)
    (paid : (e-2) * EF.Criterion.Mont.action K N ≤ t) :
    (letI : NeZero n := ⟨by have := h.residue;omega⟩
     tail (pair (seed (pick n).1 : ZMod n) u).1 (e-2) ≠ 0) ∧
      CM.V n.size < CM.U n.size ∧ CM.U n.size < t := by
  have := h.large
  have := h.width
  have := h.residue
  have hb : 65 ≤ n.size := by omega
  have hn : 0 < n := by omega
  have he := h.split
  have hf := h.flag
  rw [usePlus,decide_eq_true_eq,Nat.size_eq_bits_len,h.suffix] at hf
  have hu := (shape he h.odd (by omega)).mp hf
  have hs : n+1 = 2^(e-2+2)*u := by rw [Nat.sub_add_cancel (by omega : 2 ≤ e),he]
  have hc : u < (2^(e-2+2))^2 := by rw [Nat.sub_add_cancel (by omega : 2 ≤ e)];exact hu
  refine ⟨?_,cubic_clock hk hn hR hb hw hs hc paid⟩
  intro hz
  apply h.composite
  apply (exact_branch hs (Nat.odd_iff.mpr (by omega)) h.odd hc (by omega)).mp
  simp [branch,hn,show n%24 ≠ 15 by omega,Nat.sub_add_cancel (by omega : 2 ≤ e),h.noHit,hz]

end BitRace.PlusTrace.Strip

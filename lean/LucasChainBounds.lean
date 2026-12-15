import LucasFusion

/-!
用指数目标之间的间隔证明加法链长度下界。原链允许回落和重复，
因此在每个分界点先把不超过分界点的指令筛出来。
-/

namespace LucasFusion
open Finset

-- 下标 d 代表系数 d+1。把每个桶加入所有包含它的后缀，重数正好等于系数。
theorem bucketSum (k : ℕ) (bucket : ℕ → ℕ) :
    (∑ j ∈ range k, ∑ d ∈ range k, if j ≤ d then bucket d else 0) =
      ∑ d ∈ range k, (d + 1) * bucket d := by
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro d hd
  have he : (range k).filter (fun j => j ≤ d) = range (d + 1) := by
    rw [mem_range] at hd
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, he, sum_const, card_range, smul_eq_mul]

private theorem restrictChain {v w n} (r : Chain v w n) (x : ℕ) :
    ∃ p q, p + q = n ∧ Chain (v.filter (· ≤ x)) (w.filter (· ≤ x)) p ∧
      ∀ b : ℕ, x ≤ b → (∀ i ∈ v, i ≤ b) → ∀ i ∈ w, i ≤ b * 2^q := by
  induction r with
  | nil v => exact ⟨0, 0, rfl, .nil _, fun b _ h => by simpa using h⟩
  | @step v i j hi hj =>
    rw [filter_insert]
    by_cases h : i + j ≤ x
    · rw [ite_eq_left h]
      refine ⟨1, 0, rfl, .step (mem_filter.mpr ⟨hi, by omega⟩)
        (mem_filter.mpr ⟨hj, by omega⟩), ?_⟩
      intro b hb hv a ha
      rw [pow_zero, mul_one]
      rcases mem_insert.mp ha with rfl | ha
      · exact h.trans hb
      · exact hv _ ha
    · rw [ite_eq_right h]
      refine ⟨0, 1, rfl, .nil _, ?_⟩
      intro b _ hv a ha
      rw [pow_one, mul_two]
      rcases mem_insert.mp ha with rfl | ha
      · exact Nat.add_le_add (hv _ hi) (hv _ hj)
      · exact (hv _ ha).trans (Nat.le_add_right _ _)
  | seq _ _ l r =>
    obtain ⟨a, b, el, rl, hl⟩ := l
    obtain ⟨c, d, er, rr, hr⟩ := r
    refine ⟨a+c, b+d, by omega, rl.seq rr, ?_⟩
    intro t ht hv
    rw [pow_add, ← mul_assoc]
    exact hr _ (ht.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos b))) (hl _ ht hv)

-- 按降序列出目标，最后一个目标从指数 1 起算。
def gapCost (y : ℕ) : List ℕ → ℕ
  | [] => (y - 1).size
  | x :: xs => ((y - 1) / x).size + gapCost x xs

theorem gapBound {w n y} {xs : List ℕ} (r : Chain {1} w n) (hy : y ∈ w)
    (hs : (y :: xs).Pairwise (· ≥ ·)) (ht : ∀ x ∈ xs, 0 < x ∧ x ∈ w) :
    gapCost y xs ≤ n := by
  induction xs generalizing w n y with
  | nil =>
    obtain ⟨p, q, e, _, h⟩ := restrictChain r 1
    have u := h 1 le_rfl (by simp) y hy
    rw [one_mul] at u
    rw [gapCost, Nat.size_le]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show q ≤ n by omega)
    have := Nat.two_pow_pos n
    omega
  | cons x xs ih =>
    obtain ⟨hx, hw⟩ := ht x (by simp)
    obtain ⟨p, q, e, rp, h⟩ := restrictChain r x
    rw [filter_singleton, ite_eq_left (show 1 ≤ x from hx)] at rp
    have tail := (List.pairwise_cons.mp hs).2
    have small := ih rp (mem_filter.mpr ⟨hw, le_rfl⟩) tail (by
      intro i hi
      obtain ⟨hp, hm⟩ := ht i (List.mem_cons_of_mem _ hi)
      exact ⟨hp, mem_filter.mpr ⟨hm, (List.pairwise_cons.mp tail).1 i hi⟩⟩)
    have u := h x le_rfl (by simpa using (show 1 ≤ x from hx)) y hy
    have hq : ((y - 1) / x).size ≤ q := by
      rw [Nat.size_le, Nat.div_lt_iff_lt_mul hx, mul_comm]
      have := Nat.mul_pos hx (Nat.two_pow_pos q)
      omega
    rw [gapCost]
    omega

-- 直接核对给出的加数，成功时重放恰好使用所列的指令条数。
def checkChain (v : Finset ℕ) : List (ℕ × ℕ) → Option (Finset ℕ)
  | [] => some v
  | (i,j) :: tail =>
    if i ∈ v ∧ j ∈ v then checkChain (insert (i+j) v) tail else none

theorem checked {v w} {steps : List (ℕ × ℕ)} (h : checkChain v steps = some w) :
    Chain v w steps.length := by
  induction steps generalizing v with
  | nil =>
    simp [checkChain] at h
    subst w
    exact .nil _
  | cons ij steps ih =>
    obtain ⟨i,j⟩ := ij
    rw [checkChain] at h
    split at h
    · rename_i hmem
      rw [List.length_cons, add_comm]
      exact .seq (.step hmem.1 hmem.2) (ih h)
    · contradiction

-- 461 的四个目标。上界逐条验算，下界对所有允许回落的加法链成立。
theorem optimal460 :
    (∃ w, Chain {1} w 11 ∧ ∀ i ∈ [460,230,92,20], i ∈ w) ∧
    (∀ w n, Chain {1} w n → (∀ i ∈ [460,230,92,20], i ∈ w) → 11 ≤ n) := by
  constructor
  · let steps : List (ℕ × ℕ) := [(1,1),(2,2),(2,4),(4,6),(10,10),(20,6),
      (20,26),(46,46),(92,92),(46,184),(230,230)]
    let w : Finset ℕ := {1,2,4,6,10,20,26,46,92,184,230,460}
    have h : checkChain {1} steps = some w := by decide +revert
    exact ⟨w, checked h, by simp [w]⟩
  · intro w n r h
    have b := gapBound (xs := [230,92,20]) r (h 460 (by simp)) (by decide) (by
      intro i hi
      exact ⟨by simp at hi; omega, h i (List.mem_cons_of_mem _ hi)⟩)
    exact (show 11 ≤ gapCost 460 [230,92,20] by decide).trans b

end LucasFusion

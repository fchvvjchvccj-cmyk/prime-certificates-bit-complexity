import Mathlib

namespace LucasSharedPowers

private def Chain (v : List ℕ) : Prop :=
  v.head? = some 1 ∧
    ∀ (i u : ℕ), 0 < i → v[i]? = some u →
      ∃ x ∈ v.take i, ∃ y ∈ v.take i, u = x + y

-- 只在末尾追加，因而旧位置的见证不变，新位置可引用整个旧链。
private theorem appendSum {v : List ℕ} (hv : Chain v) {x y : ℕ}
    (hx : x ∈ v) (hy : y ∈ v) : Chain (v ++ [x + y]) := by
  refine ⟨by rw [List.head?_append, hv.1]; rfl, ?_⟩
  intro i u hi hu
  by_cases h : i < v.length
  · rw [List.getElem?_append_left h] at hu
    rw [List.take_append_of_le_length h.le]
    exact hv.2 i u hi hu
  have hi' := (List.getElem?_eq_some_iff.mp hu).choose
  simp only [List.length_append, List.length_singleton] at hi'
  have he : i = v.length := by omega
  subst i
  rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hu
  rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
  exact ⟨x, hx, y, hy, (Option.some.inj hu).symm⟩

-- 从链中任意已有的 a 开始，逐位倍增，遇到奇数再加一次 a。
private theorem scale (v : List ℕ) (hv : Chain v) (a : ℕ) (ha : a ∈ v)
    (n : ℕ) (hn : 0 < n) :
    ∃ w : List ℕ, Chain w ∧ v ⊆ w ∧ a * n ∈ w ∧
      w.length ≤ v.length + 2 * n.log2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 2 ≤ n
    · obtain ⟨w, hw, sub, hm, len⟩ := ih (n / 2) (by omega) (by omega)
      let b := a * (n / 2)
      let t := w ++ [b + b]
      have ht : Chain t := appendSum hw hm hm
      have st : v ⊆ t := List.Subset.trans sub (List.subset_append_left _ _)
      have hb : b + b ∈ t := by simp [t]
      rw [Nat.log2_def n, ite_eq_left h]
      have lt : t.length = w.length + 1 := by simp [t]
      by_cases he : n = n / 2 + n / 2
      · refine ⟨t, ht, st, ?_, by omega⟩
        rwa [show a * n = b + b from by unfold b; rw [← Nat.mul_add, ← he]]
      · refine ⟨t ++ [b + b + a], appendSum ht hb (st ha),
          List.Subset.trans st (List.subset_append_left _ _), ?_, ?_⟩
        · have ho : (n / 2 + n / 2).succ = n := by omega
          have eq : b + b + a = a * n := by
            unfold b
            rw [← Nat.mul_add, ← Nat.mul_succ, ho]
          simp [eq]
        · simp only [List.length_append, List.length_singleton]
          omega
    · have one : n = 1 := by omega
      exact ⟨v, hv, fun _ hx => hx, by simpa [one] using ha, by omega⟩

private def weight (Q : Finset ℕ) : ℕ := Q.prod (fun q => q)

-- 向下取整的二进制对数可直接相加，不必为每个子树多收一个单位。
private theorem logMul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x.log2 + y.log2 ≤ (x * y).log2 := by
  rw [Nat.le_log2 (Nat.mul_pos hx hy).ne', pow_add]
  exact Nat.mul_le_mul (Nat.log2_self_le hx.ne') (Nat.log2_self_le hy.ne')

-- 进入一棵子树时链里已有补积 a，且 a 乘上子树的全部因子恰好为 m。
-- 左右子树顺序扩展同一条链，右侧结束后仍保留左侧的所有商。
private theorem share (m d : ℕ) (Q : Finset ℕ) (hcard : Q.card ≤ 2 ^ d)
    (hp : ∀ q ∈ Q, 0 < q) (v : List ℕ) (hv : Chain v)
    (a : ℕ) (ha : a ∈ v) (hm : a * weight Q = m) :
    ∃ w : List ℕ, Chain w ∧ v ⊆ w ∧ (∀ q ∈ Q, m / q ∈ w) ∧
      w.length ≤ v.length + 2 * (weight Q).log2 * d := by
  induction d generalizing Q v a with
  | zero =>
    refine ⟨v, hv, fun _ hx => hx, ?_, by simp⟩
    intro q hq
    have eq : Q = {q} := by
      simp only [pow_zero] at hcard
      ext r
      exact ⟨fun hr => Finset.mem_singleton.mpr (Finset.card_le_one.mp hcard r hr q hq),
        fun hr => (Finset.mem_singleton.mp hr).symm ▸ hq⟩
    have hmq : a * q = m := by simpa [weight, eq] using hm
    rw [← hmq, Nat.mul_div_cancel _ (hp q hq)]
    exact ha
  | succ d ih =>
    rw [pow_succ] at hcard
    obtain ⟨A, hA, ca⟩ := Finset.exists_subset_card_eq
      (show min (2^d) Q.card ≤ Q.card from min_le_right _ _)
    let B := Q \ A
    have cb : B.card ≤ 2^d := by
      rw [show B.card = Q.card - A.card from Finset.card_sdiff_of_subset hA]
      omega
    have pa : ∀ q ∈ A, 0 < q := fun q hq => hp q (hA hq)
    have pb : ∀ q ∈ B, 0 < q := fun q hq => hp q (Finset.mem_sdiff.mp hq).1
    have xa : 0 < weight A := Finset.prod_pos pa
    have xb : 0 < weight B := Finset.prod_pos pb
    have prod : weight B * weight A = weight Q :=
      Finset.prod_sdiff (f := fun q => q) hA
    obtain ⟨u, hu, su, bu, lu⟩ := scale v hv a ha (weight B) xb
    obtain ⟨w, hw, sw, qw, lw⟩ := ih A (by omega) pa u hu _ bu
      (by rw [mul_assoc, prod, hm])
    obtain ⟨t, ht, st, bt, lt⟩ := scale w hw a (sw (su ha)) (weight A) xa
    obtain ⟨z, hz, sz, qz, lz⟩ := ih B cb pb t ht _ bt
      (by rw [mul_assoc, mul_comm (weight A), prod, hm])
    refine ⟨z, hz, fun _ hx => sz (st (sw (su hx))), ?_, ?_⟩
    · intro q hq
      by_cases h : q ∈ A
      · exact sz (st (qw q h))
      · exact qz q (Finset.mem_sdiff.mpr ⟨hq, h⟩)
    · have logs := logMul xb xa
      rw [prod] at logs
      calc
        z.length ≤ v.length + 2 * ((weight B).log2 + (weight A).log2) * (d + 1) := by
          linear_combination lu + lw + lt + lz
        _ ≤ v.length + 2 * (weight Q).log2 * (d + 1) := by gcongr

private theorem logBound {n m : ℕ} (hn : 0 < n) (hle : n ≤ m) :
    n.log2 ≤ m.size :=
  (Nat.lt_size.mpr ((Nat.log2_self_le hn.ne').trans hle)).le

end LucasSharedPowers

open LucasSharedPowers

theorem Conjectures.PrimeCertificates.UpperLucasSharedPowers : (by
  classical
  exact
    ∀ (m : ℕ) (Q : Finset ℕ), 0 < m → (∀ q ∈ Q, q.Prime) →
      (Q.prod (fun q => q)) ∣ m →
      ∃ v : List ℕ, v.head? = some 1 ∧
        (∀ (i : ℕ) (u : ℕ), 0 < i → v[i]? = some u →
          ∃ x ∈ v.take i, ∃ y ∈ v.take i, u = x+y) ∧
        m ∈ v ∧ (∀ q ∈ Q, m / q ∈ v) ∧
        v.length - 1 ≤ 4*m.size*(Q.card.size+1)) := by
  intro m Q hm hp hd
  have pos : ∀ q ∈ Q, 0 < q := fun q hq => (hp q hq).pos
  have pq : 0 < weight Q := Finset.prod_pos pos
  have le : weight Q ≤ m := Nat.le_of_dvd hm hd
  let r := m / weight Q
  have hr : 0 < r := Nat.div_pos le pq
  have init : Chain [1] := by
    refine ⟨rfl, ?_⟩
    intro i u hi hu
    have h := (List.getElem?_eq_some_iff.mp hu).choose
    simp only [List.length_singleton] at h
    omega
  -- 先把 m 和余因子 r 放入同一条链，再从 r 出发共享计算所有商。
  obtain ⟨v, hv, sv, mv, lv⟩ := scale [1] init 1 (by simp) m hm
  obtain ⟨w, hw, sw, rw', lw⟩ := scale v hv 1 (sv (by simp)) r hr
  rw [one_mul] at mv rw'
  obtain ⟨z, hz, sz, qz, lz⟩ := share m Q.card.size Q (Nat.lt_size_self _).le
    pos w hw r rw' (Nat.div_mul_cancel hd)
  refine ⟨z, hz.1, hz.2, sz (sw mv), qz, ?_⟩
  have lm := logBound hm le_rfl
  have lr := logBound hr (show r ≤ m from Nat.div_le_self _ _)
  have lq := logBound pq le
  simp only [List.length_singleton] at lv
  have budget : w.length ≤ 1 + 4 * m.size := by omega
  have cost : 2 * (weight Q).log2 * Q.card.size ≤ 4 * m.size * Q.card.size := by
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_add, Nat.mul_one]
  omega

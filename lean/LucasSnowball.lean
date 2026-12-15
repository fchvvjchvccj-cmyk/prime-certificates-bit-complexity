import LucasFusion

/-!
联合窗口的计数证明。未合并的各列形成一个多重集，每个条目包含向量和指数。
拆分只复制已有的指数，合并相同向量的两个条目才需要一次模乘。
-/

namespace LucasFusion.Snowball
open Multiset

-- 所有奇数系数都能写成 2j+1，只对正下标的后缀作加倍。
theorem oddBuckets (b : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range b, (2*j+1)*f j) =
      (∑ j ∈ Finset.range b, f j) +
        2 * ∑ i ∈ Finset.range b, ∑ j ∈ Finset.range b, if i < j then f j else 0 := by
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have h : (Finset.range b).filter (fun i => i < j) = Finset.range j := by
    rw [Finset.mem_range] at hj
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, h, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

abbrev Entry (k : ℕ) := (Fin k → ℕ) × ℕ

variable {k : ℕ}

def mass (A : Multiset (Entry k)) (i : Fin k) : ℕ :=
  (A.map fun p => p.1 i * p.2).sum

def available (A : Multiset (Entry k)) (v : Finset ℕ) :=
  ∀ p ∈ A, p.2 ∈ v

/-- 记录实际拆分的向量列表及非空桶合并次数。 -/
inductive Trace : Multiset (Entry k) → Multiset (Entry k) → List (Fin k → ℕ) → ℕ → Prop where
  | done (A) : Trace A A [] 0
  | split {A B s n} {x y : Fin k → ℕ} {e : ℕ} :
      Trace ((x,e) ::ₘ (y,e) ::ₘ A) B s n →
      Trace ((x+y,e) ::ₘ A) B ((x+y) :: s) n
  | merge {A B s n} {x : Fin k → ℕ} {e f : ℕ} :
      Trace ((x,e+f) ::ₘ A) B s n →
      Trace ((x,e) ::ₘ (x,f) ::ₘ A) B s (n+1)

theorem accounting {A B : Multiset (Entry k)} {s n} (r : Trace A B s n) :
    A.card + s.length = B.card + n ∧ ∀ i, mass A i = mass B i := by
  induction r with
  | done => exact ⟨rfl, fun _ => rfl⟩
  | split _ ih =>
    refine ⟨by simp only [card_cons, List.length_cons]; simp only [card_cons] at ih; omega, ?_⟩
    intro i
    rw [← ih.2 i]
    simp [mass, add_mul, add_assoc]
  | merge _ ih =>
    refine ⟨by simp only [card_cons]; simp only [card_cons] at ih; omega, ?_⟩
    intro i
    rw [← ih.2 i]
    simp [mass, mul_add, add_assoc]

theorem compileTrace {A B : Multiset (Entry k)} {s n} (r : Trace A B s n)
    {v : Finset ℕ} (h : available A v) :
    ∃ w, Chain v w n ∧ available B w := by
  induction r generalizing v with
  | done => exact ⟨_, .nil _, h⟩
  | split _ ih =>
    apply ih
    simp [available] at h ⊢
    exact h
  | @merge A B s n x e f _ ih =>
    simp [available] at h
    have step : Chain v (insert (e+f) v) 1 := .step h.1 h.2.1
    obtain ⟨w, rw', hw⟩ := ih (v := insert (e+f) v) (by
      intro p hp
      rcases mem_cons.mp hp with rfl | ha
      · exact Finset.mem_insert_self _ _
      · exact step.sub (h.2.2 p.1 p.2 ha))
    rw [add_comm n]
    exact ⟨w, .seq step rw', hw⟩

def outputs (E : Fin k → ℕ) : Multiset (Entry k) :=
  (Finset.univ : Finset (Fin k)).val.map fun j => ((fun i => if j = i then 1 else 0), E j)

theorem outputMass (E : Fin k → ℕ) (i : Fin k) : mass (outputs E) i = E i := by
  unfold mass outputs
  rw [Multiset.map_map]
  change (∑ j : Fin k, (if j = i then 1 else 0) * E j) = E i
  simp [ite_mul]

-- 用每位的取值范围给全部不同向量计数。
theorem keyBound {keys : List (Fin k → ℕ)} {width : ℕ}
    (hd : keys.Nodup) (hr : ∀ v ∈ keys, ∀ i, v i < 2^width) :
    keys.length ≤ 2^(width*k) := by
  classical
  let pack := fun (v : Fin k → Fin (2^width)) (i : Fin k) => (v i).val
  have sub : keys.toFinset ⊆ Finset.univ.image pack := by
    intro v hv
    exact Finset.mem_image.mpr ⟨fun i => ⟨v i, hr v (List.mem_toFinset.mp hv) i⟩,
      Finset.mem_univ _, rfl⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa [List.toFinset_card_of_nodup hd, Fintype.card_fun, pow_mul] using h

def allKeys (s : List (Fin k → ℕ)) : List (Fin k → ℕ) :=
  0 :: (s ++ (List.finRange k).map fun j i => if j = i then 1 else 0)

-- 只对已写入的非零列计数。空桶首次接收指数时无需乘法。
theorem vectorCost {A : Multiset (Entry k)} {s} {n h d width : ℕ} {E : Fin k → ℕ}
    (r : Trace A (outputs E) s n)
    (columns : A.card ≤ d) (powers : ∀ p ∈ A, ∃ j ≤ h, p.2 = 2^j)
    (unique : (allKeys s).Nodup) (bound : ∀ v ∈ allKeys s, ∀ i, v i < 2^width)
    (a N : ℕ) :
    ∃ w, Run (fun x y => x*y % N) {a % N} w (h+n) ∧
      (∀ i, a^(mass A i) % N ∈ w) ∧
      h + n + 2*k + 1 ≤ h + d + 2^(width*k) := by
  obtain ⟨eq, inv⟩ := accounting r
  have limit := keyBound unique bound
  simp only [allKeys, List.length_cons, List.length_append, List.length_map,
    List.length_finRange] at limit
  have size : (outputs E).card = k := by simp [outputs]
  obtain ⟨v, rv, hv⟩ := ladder (Finset.mem_singleton_self (1 : ℕ)) h
  obtain ⟨t, rt, ht⟩ := compileTrace r (v := v) (by
    intro p hp
    obtain ⟨j, hj, e⟩ := powers p hp
    simpa [term, e] using hv j hj)
  have run := replay (rv.seq rt) a N
  rw [Finset.image_singleton, pow_one] at run
  refine ⟨_, run, ?_, by omega⟩
  intro i
  rw [inv, outputMass]
  apply Finset.mem_image_of_mem
  exact ht _ (Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)

end LucasFusion.Snowball

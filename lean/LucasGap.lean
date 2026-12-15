import LucasFlex

/-! 已给定奇因子时，固定商幂与等价检验间的无界步数差。
这里的奇因子允许合数，定理不声称构成完整的 Lucas 素性证书。 -/
namespace LucasGap
open LucasFusion Finset

def wt (x : ℕ) := x.bitIndices.length

private theorem evenWt (x : ℕ) : wt (2*x) = wt x := by
  simp [wt, Nat.bitIndices_two_mul]

private theorem oddWt (x : ℕ) : wt (2*x+1) = wt x + 1 := by
  simp [wt, Nat.bitIndices_two_mul_add_one]

private theorem halves (x : ℕ) : ∃ u, x = 2*u ∨ x = 2*u+1 := ⟨x/2, by omega⟩

private theorem succWt (x : ℕ) : wt (x+1) ≤ wt x + 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    obtain ⟨u, rfl | rfl⟩ := halves x
    · rw [oddWt, evenWt]
    · rw [show 2*u+1+1 = 2*(u+1) by omega, evenWt, oddWt]
      exact (ih u (by omega)).trans (Nat.le_succ _)

theorem addWt (x y : ℕ) : wt (x+y) ≤ wt x + wt y := by
  by_cases zero : x+y = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp zero
    simp
  obtain ⟨u, hx⟩ := halves x
  obtain ⟨v, hy⟩ := halves y
  have h := addWt u v
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rw [← mul_add, evenWt, evenWt, evenWt]
    exact h
  · rw [show 2*u+(2*v+1) = 2*(u+v)+1 by omega, oddWt, evenWt, oddWt]
    omega
  · rw [show 2*u+1+2*v = 2*(u+v)+1 by omega, oddWt, oddWt, evenWt]
    omega
  · rw [show 2*u+1+(2*v+1) = 2*(u+v+1) by omega, evenWt, oddWt, oddWt]
    have := succWt (u+v)
    omega
termination_by x+y
decreasing_by omega

-- s 是异指数相加的次数。第二条约束为下一次异指数相加留出增长余量。
private def inv (V : Finset ℕ) (n s : ℕ) :=
  (∀ x ∈ V, x^5 * 2^s ≤ 32^n ∧ wt x ≤ 2^s) ∧
  (∀ x ∈ V, ∀ y ∈ V, x ≠ y → (x+y)^5 * 2^s ≤ 16 * 32^n)

private theorem triple {V n s} (h : inv V n s) {x y z : ℕ}
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    (x+y+z)^5 * 2^s ≤ 243 * 32^n := by
  let t := max x (max y z)
  have ht : t ∈ V := by
    unfold t
    rcases le_total y z with e | e
    · rw [max_eq_right e]
      rcases le_total x z with f | f
      · rwa [max_eq_right f]
      · rwa [max_eq_left f]
    · rw [max_eq_left e]
      rcases le_total x y with f | f
      · rwa [max_eq_right f]
      · rwa [max_eq_left f]
  calc
    _ ≤ (3*t)^5 * 2^s := by gcongr; unfold t; omega
    _ = 243 * (t^5 * 2^s) := by rw [mul_pow, mul_assoc]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (h.1 t ht).1

private theorem extendInv {V n s} (h : inv V n s) {x y : ℕ} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ t, inv (insert (x+y) V) (n+1) t := by
  suffices aux : ∃ t, s ≤ t ∧ t ≤ s+1 ∧ (x+y)^5 * 2^t ≤ 32^(n+1) ∧ wt (x+y) ≤ 2^t by
    obtain ⟨t,lo,hi,size,bits⟩ := aux
    have bound : 2^t ≤ 2^s * 2 := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hi
    refine ⟨t, ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | mem
      · exact ⟨size,bits⟩
      obtain ⟨a,b⟩ := h.1 z mem
      refine ⟨?_, b.trans (Nat.pow_le_pow_right (by decide) lo)⟩
      have := Nat.mul_le_mul_left (z^5) bound
      rw [← mul_assoc] at this
      rw [pow_succ 32 n]
      omega
    · intro u hu v hv diff
      have a : (u+v)^5 * 2^s ≤ 243 * 32^n := by
        rcases mem_insert.mp hu with rfl | m
        · exact triple h hx hy (mem_of_mem_insert_of_ne hv (Ne.symm diff))
        rcases mem_insert.mp hv with rfl | l
        · rw [add_comm u]
          exact triple h hx hy m
        have := h.2 u m v l diff
        omega
      have := Nat.mul_le_mul_left ((u+v)^5) bound
      rw [← mul_assoc] at this
      rw [pow_succ 32 n]
      omega
  by_cases e : x = y
  · subst y
    refine ⟨s, le_rfl, by omega, ?_, ?_⟩
    · rw [← two_mul, mul_pow, mul_assoc, pow_succ 32 n, mul_comm (32^n)]
      exact Nat.mul_le_mul_left 32 (h.1 x hx).1
    · rw [← two_mul, evenWt]
      exact (h.1 x hx).2
  · refine ⟨s+1, by omega, le_rfl, ?_, ?_⟩
    · have := h.2 x hx y hy e
      rw [pow_succ 2 s, ← mul_assoc, pow_succ 32 n]
      omega
    · have a := (h.1 x hx).2
      have b := (h.1 y hy).2
      have := addWt x y
      rw [pow_succ]
      omega

private theorem runInv {V W n p s} (chain : Chain V W n) (h : inv V p s) :
    ∃ t, inv W (p+n) t := by
  induction chain generalizing p s with
  | nil => exact ⟨_,h⟩
  | step hx hy => exact extendInv h hx hy
  | seq _ _ l r =>
    obtain ⟨_,a⟩ := l h
    rw [← add_assoc]
    exact r a

-- 任意两项目标，允许链中指数重复或回落。
theorem weightBound {W n x y} (chain : Chain {1} W n) (hx : x ∈ W) (hy : y ∈ W) :
    x^5 * wt y ≤ 32^n := by
  have start : inv {1} 0 0 := by
    constructor
    · simp [show wt 1 = 1 by decide]
    · simp
  obtain ⟨s,hs⟩ := runInv chain start
  rw [zero_add] at hs
  exact (Nat.mul_le_mul_left _ (hs.1 _ hy).2).trans (hs.1 _ hx).1


def Q (k : ℕ) := 1 + (2^k + 1) * 2^k
def D (k : ℕ) := 2^k * (2^k - 1) + 1
def H (k : ℕ) := 2^(4*k) + (2^(2*k) + 1)

theorem factor (k : ℕ) : H k = Q k * D k ∧
    2^k + D k = 2^(2*k) + 1 ∧ 1 + (2^k-1) * Q k = 2^(3*k) := by
  unfold Q D H
  rw [mul_comm 4 k, mul_comm 2 k, mul_comm 3 k, pow_mul, pow_mul, pow_mul]
  have h : 2^k = 2^k - 1 + 1 := by have := Nat.two_pow_pos k; omega
  generalize 2^k = x at *
  generalize x - 1 = y at *
  rw [h]
  exact ⟨by ring, by ring, by ring⟩

theorem valid (k : ℕ) (hk : 0 < k) :
    1 < Q k ∧ Odd (Q k) ∧ Q k ∣ H k ∧ (2^k+1).Coprime (Q k) := by
  have h : 0 < 2^k := Nat.two_pow_pos _
  refine ⟨?_, ?_, ⟨_, (factor k).1⟩, ?_⟩
  · exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) h)
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    unfold Q
    rw [pow_succ]
    exact ⟨(2^i * 2 + 1) * 2^i, by ring⟩
  · rw [Q, Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _

theorem complement (k : ℕ) (hk : 0 < k) :
    1 < D k ∧ Odd (D k) ∧ D k ∣ H k ∧ (2^k-1).Coprime (D k) ∧ Odd (2^k-1) := by
  have hx : 1 < 2^k := Nat.one_lt_two_pow hk.ne'
  refine ⟨?_, ?_, ⟨Q k, (factor k).1.trans (mul_comm _ _)⟩, ?_, ?_⟩
  · unfold D
    have := Nat.mul_pos (by omega : 0 < 2^k) (by omega : 0 < 2^k-1)
    omega
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨2^i*(2^(i+1)-1), by unfold D; rw [pow_succ]; ring⟩
  · rw [D, add_comm, mul_comm (2^k), Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    refine ⟨2^i-1, ?_⟩
    rw [pow_succ]
    have := Nat.two_pow_pos i
    omega

-- 两个平移都只读取已有幂，缩放量 u 可取任意正整数。
theorem replace {R : Type*} [CommRing R] {k u : ℕ} (hk : 0 < k) (hu : 0 < u) (a : R)
    (ha : a ^ (u * H k) = -1) :
    (IsUnit (a ^ (2 * (u * H k) / Q k) - 1) ↔
      IsUnit (a ^ (u * (2^(2*k)+1)) + a ^ (u * 2^k))) ∧
    (IsUnit (a ^ (2 * (u * H k) / D k) - 1) ↔
      IsUnit (a ^ (u * 2^(3*k)) + a ^ u)) := by
  obtain ⟨hp,ho,hd,_⟩ := valid k hk
  obtain ⟨dp,doo,dd,dj,odd⟩ := complement k hk
  have h : 0 < u * H k := by unfold H; positivity
  constructor
  · have eq : u * H k / Q k = u * D k := by
      rw [Nat.mul_div_assoc _ hd, (factor k).1, Nat.mul_div_cancel_left _ (by omega : 0 < Q k)]
    rw [LucasFlex.shifted (b := u * 2^k) ha h hp ho (dvd_mul_of_dvd_right hd u)
      (Nat.coprime_one_left _), eq, one_mul, ← mul_add, (factor k).2.1]
    simp
  · have eq : u * H k / D k = u * Q k := by
      rw [Nat.mul_div_assoc _ dd, (factor k).1, Nat.mul_div_cancel _ (by omega : 0 < D k)]
    have e : u + (2^k-1) * (u * Q k) = u * 2^(3*k) := by
      rw [← (factor k).2.2]
      ring
    rw [LucasFlex.shifted (b := u) ha h dp doo (dvd_mul_of_dvd_right dd u) dj,
      eq, e, odd.neg_pow, one_pow, neg_mul, one_mul, sub_neg_eq_add]

private theorem ones (k : ℕ) : wt (2^k-1) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := Nat.two_pow_pos k
    rw [pow_succ, show 2^k * 2 - 1 = 2*(2^k-1)+1 by omega, oddWt, ih]

private theorem shift (k x : ℕ) : wt (2^k * x) = wt x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, evenWt, ih]

theorem dense (k : ℕ) (hk : 0 < k) : wt (2 * H k / Q k) = k + 1 := by
  have hp := (valid k hk).1
  rw [(factor k).1, Nat.mul_div_assoc _ (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (by omega : 0 < Q k), evenWt, D]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ', mul_assoc, oddWt, shift, ← pow_succ', ones]

theorem lower {W n k t r} (hk : 0 < k) (ht : 2^t ≤ k+1) (c : Chain {1} W n)
    (hh : 2^r * H k ∈ W) (hd : 2 * (2^r * H k) / Q k ∈ W) :
    5*(r+4*k) + t ≤ 5*n := by
  have b := weightBound c hh hd
  have d := dvd_mul_of_dvd_right (valid k hk).2.2.1 2
  rw [mul_left_comm 2, Nat.mul_div_assoc _ d, shift, dense k hk] at b
  have e : 2^(5*(r+4*k)+t) ≤ 2^(5*n) := by
    rw [pow_add, mul_comm 5 (r+4*k), pow_mul 2 (r+4*k) 5, pow_mul 2 5 n]
    change (2^(r+4*k))^5 * 2^t ≤ 32^n
    apply le_trans _ b
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.le_add_right _ _)) _) ht
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e

def targets (W : Finset ℕ) (r k : ℕ) :=
  2^r * H k ∈ W ∧ 2^r * (2^(2*k)+1) ∈ W ∧ 2^r * 2^k ∈ W ∧
  2^r * 2^(3*k) ∈ W ∧ 2^r ∈ W

theorem upper (r k : ℕ) :
    ∃ W, Chain {1} W (r+4*k+2) ∧ targets W r k := by
  obtain ⟨v,c,hv⟩ := ladder (mem_singleton_self (1 : ℕ)) (r+4*k)
  have get (j : ℕ) (hj : j ≤ 4*k) : 2^r * 2^j ∈ v := by
    simpa [term, pow_add] using hv (r+j) (by omega)
  have one : 2^r ∈ v := by simpa using get 0 (by omega)
  have s := c.seq (.step (get (2*k) (by omega)) one)
  rw [show 2^r * 2^(2*k) + 2^r = 2^r * (2^(2*k)+1) by ring] at s
  have u := s.seq (.step (mem_insert_of_mem (get (4*k) le_rfl)) (mem_insert_self _ _))
  rw [← mul_add] at u
  exact ⟨_,u,mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),
    mem_insert_of_mem (mem_insert_of_mem (get k (by omega))),
    mem_insert_of_mem (mem_insert_of_mem (get (3*k) (by omega))),
    mem_insert_of_mem (mem_insert_of_mem one)⟩

-- 单个 k 对所有二次幂缩放同时有效。下界只需要读取其中一个商幂。
theorem unbounded (B : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ r : ℕ, (∃ W, Chain {1} W (r+4*k+2) ∧ targets W r k) ∧
      ∀ V n, Chain {1} V n → 2^r * H k ∈ V → 2 * (2^r * H k) / Q k ∈ V →
        r+4*k+2+B ≤ n := by
  let k := 2^(5*(B+2))
  have hk : 0 < k := Nat.two_pow_pos _
  refine ⟨k,hk,fun r => ⟨upper r k,?_⟩⟩
  intro V n c hh hd
  have := lower hk (t := 5*(B+2)) (Nat.le_succ k) c hh hd
  omega

end LucasGap

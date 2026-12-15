import LucasPacket

/-! 共同分母的次数、约分后的分离，以及单个直线种子的实际次数。 -/
namespace LucasHeight
open Polynomial
variable {K : Type*} [Field K] {D : ℕ} {p q r s : K[X]}

theorem affine (a b c : K) (hp : p.natDegree ≤ D) (hr : r.natDegree ≤ D)
    (hq : q.natDegree ≤ D) :
    (C a*p+C b*r+C c*q).natDegree ≤ D :=
  natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hp)
      ((natDegree_C_mul_le _ _).trans hr)) ((natDegree_C_mul_le _ _).trans hq)

theorem product (hp : p.natDegree ≤ D) (hr : r.natDegree ≤ D) (hq : q.natDegree ≤ D) :
    (p*r).natDegree ≤ 2*D ∧ (q*q).natDegree ≤ 2*D ∧ (r*q).natDegree ≤ 2*D := by
  rw [two_mul]
  exact ⟨natDegree_mul_le.trans (Nat.add_le_add hp hr),
    natDegree_mul_le.trans (Nat.add_le_add hq hq),
    natDegree_mul_le.trans (Nat.add_le_add hr hq)⟩

theorem reciprocal (hp : p.natDegree ≤ D) (hr : r.natDegree ≤ D)
    (hq : q.natDegree ≤ D) (np : p ≠ 0) (nq : q ≠ 0) :
    q*p ≠ 0 ∧ (q*q).natDegree ≤ 2*D ∧ (r*p).natDegree ≤ 2*D ∧
    (q*p).natDegree ≤ 2*D ∧ (q*q)*p = (q*p)*q ∧ (r*p)*q = r*(q*p) := by
  exact ⟨mul_ne_zero nq np,(product hp hr hq).2.1,(product hr hp hq).1,
    (product hq hp hq).1,by ring,by ring⟩

/-- 输入可以有公因子，输出按互素代表计高度。 -/
theorem reduced (cop : IsCoprime p q) (nq : q ≠ 0) (ns : s ≠ 0) (eq : p*s = r*q) :
    max p.natDegree q.natDegree ≤ max r.natDegree s.natDegree := by
  have div : q ∣ s := cop.symm.dvd_of_dvd_mul_right (by rw [mul_comm,eq]; exact dvd_mul_left _ _)
  have dq := natDegree_le_of_dvd div ns
  apply max_le_max _ dq
  by_cases np : p = 0
  · simp [np]
  have nr : r ≠ 0 := by
    intro h
    rw [h,zero_mul] at eq
    exact mul_ne_zero np ns eq
  have e := congrArg natDegree eq
  rw [natDegree_mul np ns,natDegree_mul nr nq] at e
  omega

/-- 较高的既约读数不可能与旧分母高度内的任何仿射组合相等。 -/
theorem fresh (cop : IsCoprime p q) (nq : q ≠ 0) (ns : s ≠ 0)
    (hr : r.natDegree ≤ D) (hs : s.natDegree ≤ D)
    (high : D < max p.natDegree q.natDegree) : p*s ≠ r*q := by
  intro e
  exact (not_lt_of_ge ((reduced cop nq ns e).trans (max_le hr hs))) high

noncomputable def orbit : List (Option K) → K[X] → K[X]
  | [], a => a
  | none::xs, a => orbit xs (a*a)
  | some x::xs, a => orbit xs (a*a*(X+C x))

theorem growth (xs : List (Option K)) (a : K[X]) (ha : a.Monic) :
    (orbit xs a).Monic ∧ 2^xs.length*a.natDegree ≤ (orbit xs a).natDegree ∧
      (orbit xs a).natDegree+1 ≤ 2^xs.length*(a.natDegree+1) := by
  induction xs generalizing a with
  | nil => simp [orbit,ha]
  | cons d xs ih =>
    cases d with
    | none =>
      obtain ⟨h,l,u⟩ := ih _ (ha.mul ha)
      rw [ha.natDegree_mul ha] at l u
      simp only [orbit,List.length_cons,pow_succ]
      exact ⟨h,by nlinarith,by nlinarith⟩
    | some x =>
      obtain ⟨h,l,u⟩ := ih _ ((ha.mul ha).mul (monic_X_add_C x))
      rw [(ha.mul ha).natDegree_mul (monic_X_add_C x),natDegree_X_add_C,ha.natDegree_mul ha] at l u
      simp only [orbit,List.length_cons,pow_succ]
      exact ⟨h,by nlinarith,by nlinarith⟩

/-- 连续数字中三种线性因子的重数，最大值与最小值之差每轮至多损失一。 -/
theorem spread (a b i j : ℕ) (hj : j ≤ 1) :
    2*(a-b) ≤ (2*a+i-(2*b+j))+1 := by omega

end LucasHeight

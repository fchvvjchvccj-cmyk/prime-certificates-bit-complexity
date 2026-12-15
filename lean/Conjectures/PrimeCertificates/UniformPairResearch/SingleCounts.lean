import Conjectures.PrimeCertificates.UniformPairResearch.SingleAlgorithm

namespace UniformPair.Single

open Finset

/-- 计数哈希集合中的元素，不假定哈希查询只需一步。 -/
theorem table_size (base r t x : ℕ) (s : Std.HashSet ℕ) :
    (babies base r t x s).2.size ≤ s.size+t := by
  induction t generalizing x s with
  | zero => simp [babies]
  | succ t ih =>
    rw [babies]
    have h := ih (x*base%r) (s.insert x)
    have le : (s.insert x).size ≤ s.size+1 := Std.HashSet.size_insert_le
    omega

/-- 与大步递归同步，仅计算命中前执行的模乘。 -/
def giantMuls (step r : ℕ) (s : Std.HashSet ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => if s.contains x then 0 else 1 + giantMuls step r s t (x*step%r)

theorem giantMuls_le (step r : ℕ) (s : Std.HashSet ℕ) (t x : ℕ) :
    giantMuls step r s t x ≤ t := by
  induction t generalizing x with
  | zero => simp [giantMuls]
  | succ t ih =>
    rw [giantMuls]
    split
    · omega
    · have := ih (x*step%r)
      omega

def sharedMuls (n r b : ℕ) :=
  if b = 0 then 0
  else if r.gcd n = 1 then
    let v := babies (n%r) r b (1%r) ∅
    b + giantMuls v.1 r v.2 (b-1) v.1
  else 0

theorem sharedMuls_le (n r b : ℕ) : sharedMuls n r b ≤ 2*b-1 := by
  unfold sharedMuls
  split
  · omega
  split
  · exact (Nat.add_le_add_left (giantMuls_le _ _ _ _ _) _).trans (by omega)
  · omega

/-- 不提前停止时的候选数量乘以每个候选的模乘上界。 -/
def searchBudget (b : ℕ) := (cap b (b^2) - (b^2+1)) * (2*b-1)

theorem searchBudget_le (b : ℕ) : searchBudget b ≤ 2*b^6+2*b^4+12*b := by
  unfold searchBudget cap
  apply (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans
  exact le_of_eq (by ring)

/-- 单个模数实际安排的同余项数。 -/
def checks (n : ℕ) := n.size*(select n).sqrt-1

theorem checks_sq_le (n : ℕ) :
    checks n ^ 2 ≤ n.size^7 + n.size^5 + 6*n.size^2 := by
  apply (Nat.pow_le_pow_left (Nat.sub_le (n.size*(select n).sqrt) 1) 2).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ ((Nat.sqrt_le' _).trans (select_bounds n).2)).trans
  exact le_of_eq (by ring)

/-- 对应 paired 中真正进入乘法分支的下标数，仍需判断全部 r² 个下标。 -/
def squareMuls (r : ℕ) := ∑ t : Fin r, ∑ i : Fin r, if i ≤ t-i then 1 else (0 : ℕ)

theorem squareMuls_eq (r : ℕ) : 2*squareMuls r = r^2+r := by
  by_cases z : r = 0
  · simp [z,squareMuls]
  let : NeZero r := ⟨z⟩
  let f (i j : Fin r) : ℕ := if i ≤ j then 1 else 0
  have eq : squareMuls r = ∑ i, ∑ j, f i j := by
    rw [squareMuls,sum_comm]
    exact sum_congr rfl (fun i _ => (Equiv.subRight i).sum_comp (f i))
  have pair (i j : Fin r) : f i j + f j i = 1 + (if i = j then 1 else 0) := by
    unfold f
    rcases lt_trichotomy i j with lt|e|gt
    · simp [lt.le,lt.not_ge,lt.ne]
    · simp [e]
    · simp [gt.le,gt.not_ge,gt.ne']
  calc
    _ = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i := by rw [two_mul,eq]; congr 1; rw [sum_comm]
    _ = ∑ i : Fin r, ∑ j : Fin r, (1 + (if i = j then 1 else (0 : ℕ))) := by
      simp only [← sum_add_distrib,pair]
    _ = _ := by simp [sum_add_distrib,sq,mul_add]

end UniformPair.Single

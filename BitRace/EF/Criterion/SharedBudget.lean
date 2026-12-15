import BitRace.EF.Criterion.SharedTest

/-! 分治求阶的所有成功、失败路径上界。此处只统计二进制幂中的模乘次数
    和合并互素证据的模乘次数，保留因子、复制、整数运算等独立费用。 -/

namespace BitRace.EF.Criterion.Shared

open Binary

def depth : Block → ℕ
  | .atom _ => 0
  | .fork L R => 1 + max (depth L) (depth R)

def nodes : Block → ℕ
  | .atom _ => 1
  | .fork L R => nodes L + nodes R

variable {x n q m : ℕ} {T : Block} {k : Bool}

theorem log_mul {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    u.log2 + v.log2 ≤ (u*v).log2 := by
  rw [Nat.le_log2 (by positivity),pow_add]
  exact Nat.mul_le_mul (Nat.log2_self_le hu.ne') (Nat.log2_self_le hv.ne')

theorem count_nodes (h : valid T) : nodes T ≤ (mass T).log2 := by
  induction T with
  | atom q => exact (Nat.le_log2 (show q.Prime from h).ne_zero).mpr (show q.Prime from h).two_le
  | fork L R ih jh =>
    exact (Nat.add_le_add (ih h.1) (jh h.2)).trans (log_mul (pos h.1) (pos h.2))

theorem calls_le (hx : x ≤ m) : calls x ≤ 2*m.log2 := by
  have h := (spec 1 0 x).2.2
  have hs := Nat.size_le_size hx
  have ht := Nat.size_le.mpr (Nat.lt_log2_self (n := m))
  omega

theorem calls_cover (m : ℕ) : m ≤ 2^(calls m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 2
    · have : 0 < 2^(calls m) := by positivity
      omega
    have hc : calls m = calls (m/2) + 1 + m%2 := by
      unfold calls
      rw [compute,ite_eq_right h]
      split <;> simp only <;> omega
    have hb := ih (m/2) (by omega)
    rw [hc,pow_add,pow_succ]
    rcases (show m%2=0 ∨ m%2=1 by omega) with he | he
    · rw [he,pow_zero,mul_one]
      omega
    · rw [he,pow_one]
      omega

/-- 无论已知标志是否由外层证明提供，子指数始终是该节点质量的约数。 -/
theorem divides (n x : ℕ) (k : Bool) (T : Block) : (solve n x k T).e ∣ mass T := by
  induction T generalizing x k with
  | atom q => simp only [solve,leaf]; split_ifs <;> simp [done,lose,mass]
  | fork L R ih jh =>
    rw [solve,mass]
    split
    · exact one_dvd _
    dsimp only
    split
    · exact mul_dvd_mul (ih _ _) (jh _ _)
    · exact one_dvd _

/-- 无已知幂等式时，即使发生整棵子树跳过，也必须付足构造保留阶的链长。 -/
theorem cover (h : valid T) (n x : ℕ) :
    (solve n x false T).e ≤ 2^(solve n x false T).powers := by
  induction T generalizing x with
  | atom q =>
    simp only [solve,leaf,Bool.false_eq_true,ite_false,count]
    split_ifs <;> simp [done,lose,calls_cover]
    exact Nat.one_le_pow _ _ (by decide)
  | fork L R ih _ =>
    rw [solve]
    split
    · simp [done]
    dsimp only
    split
    · let l := solve n (compute n x (mass R)).1 false L
      let r := solve n (compute n x l.e).1 true R
      have hr : r.e ≤ mass R := Nat.le_of_dvd (pos h.2) (divides _ _ _ _)
      have hl : l.e ≤ 2^l.powers := ih h.1 _
      rw [join]
      simp only [count]
      apply (Nat.mul_le_mul hl (hr.trans (calls_cover _))).trans
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold l
      omega
    · simp [lose]; exact Nat.one_le_pow _ _ (by decide)

theorem nodes_pos (T : Block) : 0 < nodes T := by
  induction T with
  | atom q => exact Nat.one_pos
  | fork L R ih jh => rw [nodes]; omega

theorem combine_bound (n x : ℕ) (k : Bool) (T : Block) :
    (solve n x k T).products + 1 ≤ nodes T := by
  induction T generalizing k x with
  | atom q => simp only [solve,leaf]; split_ifs <;> simp [done,lose,nodes]
  | fork L R ih jh =>
    have hl := nodes_pos L
    rw [solve,nodes]
    split
    · simp only [done]; omega
    dsimp only
    split
    · dsimp only [join]
      have hp := Nat.add_le_add (ih (compute n x (mass R)).1 k)
        (jh (compute n x (solve n (compute n x (mass R)).1 k L).e).1 true)
      omega
    · simp only [lose]; omega

theorem upper (h : valid T) (n x : ℕ) (k : Bool) :
    (solve n x k T).powers ≤ 2*(mass T).log2*(depth T+1) := by
  induction T generalizing x k with
  | atom q =>
    have hq := calls_le (le_refl q)
    simp only [solve,leaf,count,mass,depth]
    split_ifs <;> simp [done,lose,hq]
  | fork L R ih jh =>
    let y := (compute n x (mass R)).1
    let l := solve n y k L
    let r := solve n (compute n x l.e).1 true R
    have hi : l.powers ≤ 2*(mass L).log2*(depth L+1) := ih h.1 _ _
    have hj : r.powers ≤ 2*(mass R).log2*(depth R+1) := jh h.2 _ _
    have he : l.e ≤ mass L := Nat.le_of_dvd (pos h.1) (divides _ _ _ _)
    have hd := log_mul (pos h.1) (pos h.2)
    let D := max (depth L) (depth R)
    have hi' := hi.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (show depth L ≤ D from le_max_left _ _) 1))
    have hj' := hj.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (show depth R ≤ D from le_max_right _ _) 1))
    have hs : calls (mass R) + l.powers + calls l.e + r.powers ≤
        2*(mass L*mass R).log2*(1+D+1) := by
      nlinarith only [calls_le (le_refl (mass R)),calls_le he, hi', hj',hd,
        Nat.mul_le_mul_right D hd]
    rw [solve,mass,depth]
    split
    · exact Nat.zero_le _
    dsimp only
    split
    · dsimp only [join]
      simp only [count]
      exact hs
    · dsimp only [lose]
      rw [count]
      exact le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hs

theorem success_cost (h : valid T) (hc : check n x T = true) :
    n.size ≤ 3*(solve n x false T).powers := by
  have hs : n < (solve n x false T).e^3 := by
    unfold check checkWith at hc
    split at hc
    · exact (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc).2).1
    · contradiction
  apply Nat.size_le.mpr
  rw [mul_comm 3, pow_mul]
  exact hs.trans_le (Nat.pow_le_pow_left (cover h n x) 3)

end BitRace.EF.Criterion.Shared

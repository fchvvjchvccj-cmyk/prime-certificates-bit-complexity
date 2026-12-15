import BitRace.Replay.TripleJob

/-! 不假定某个判据覆盖全部大阶字。仅凭同一棵标记抽样树上重试后仍能达标，
    已能强制找到一个大阶且算术工作低于预算的成功字。 -/

namespace BitRace.Dispatch

open Replay Finset ShortOrder.Triples

variable {p b K C : ℕ} {R : ℚ}

namespace Credit

/-- 只数比预算加上公共费用还快的成功叶。 -/
def cheap (t : Tree) (b : ℕ) (R : ℚ) : Finset Bits :=
  t.leaves.filter fun z => t.accept z = true ∧ (t.cost z : ℚ) < R + b

theorem fund (t : Tree) (common : ∀ z ∈ t.leaves, b ≤ t.cost z)
    (credit : 0 ≤ t.credit R) : (b : ℚ) ≤ R*(cheap t b R).sum weight := by
  rw [Tree.credit_exact] at credit
  have bound : R*t.mass + b ≤ t.leaves.sum (fun z => weight z*(t.cost z : ℚ)) +
      R*(cheap t b R).sum weight := by
    nth_rw 1 [← mul_one (b : ℚ)]
    rw [← t.mass_one,Tree.mass,Tree.good,cheap,sum_filter,sum_filter,mul_sum,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have start : (b : ℚ) ≤ t.cost z := by exact_mod_cast common z hz
    have w := (EF.weight_pos z).le
    by_cases acc : t.accept z = true
    · simp only [acc,true_and,ite_true]
      split
      · nlinarith only [mul_le_mul_of_nonneg_left start w]
      next slow => nlinarith only [mul_le_mul_of_nonneg_left (not_lt.mp slow) w]
    · simp [acc]
      exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left start w)
  linarith only [bound,credit]

theorem rare_sum {A : Finset Bits} {w : ℕ} (len : ∀ z ∈ A, z.length = w)
    (small : 2*b*A.card < 2^w) : 2*(b : ℚ)*A.sum weight < 1 := by
  have same : A.sum weight = (A.card : ℚ) / 2^w := by
    calc
      _ = A.sum (fun _ => (1:ℚ)/2^w) := sum_congr rfl fun z hz => by rw [weight,len z hz]
      _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  rw [same,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast small

theorem contradiction_of_budget (hb : 65 ≤ b) (hc : C ≤ b) {a : ℚ}
    (pos : 0 ≤ a) (rare : 2*(b : ℚ)*a < 1)
    (bound : (b : ℚ) ≤ ((CM.U b : ℚ)+C)*a) : False := by
  have hi : CM.U b + C ≤ b^2 := by
    have := CM.U_lt_mul_pred hb
    rw [Nat.mul_sub,mul_one,← sq] at this
    omega
  have rat : (CM.U b : ℚ)+C ≤ (b:ℚ)^2 := by exact_mod_cast hi
  have bp : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  nlinarith only [bound,mul_le_mul_of_nonneg_right rat pos,mul_lt_mul_of_pos_left rare bp,bp]

end Credit

/-- 一项不依赖认证器、分解存在性或所用求幂算法的必要条件。 -/
theorem fast_large {S : Type} (B : Marked.Core S) (K : ℕ) (hp : p.Prime)
    (hb : 131072 ≤ p.size) (hc : C ≤ p.size)
    (credit : 0 ≤ (B.tree p).credit ((CM.U p.size : ℚ)+C)) :
    ∃ z : Bits, z.length = WordScan.width p.size ∧ great K p z ∧ B.yes p z = true ∧
      p.size + 3*WordScan.width p.size + B.work p z + 6 < CM.U p.size + C := by
  let R : ℚ := CM.U p.size + (C:ℚ)
  let T := B.tree p
  let A := Credit.cheap T p.size R
  have len (z : Bits) (h : z ∈ A) := (B.leaf p z).mp (mem_filter.mp h).1
  have lower : (p.size : ℚ) ≤ R * A.sum weight := by
    apply Credit.fund T _ credit
    intro z hz
    rw [show T = B.tree p from rfl,(B.clocks p z ((B.leaf _ _).mp hz)).2]
    omega
  by_contra! miss
  have low : ∀ z ∈ A, orderOf ((Marked.base z : ZMod p)*scale K p) ≤ 2^target p.size 4 := by
    intro z hz
    by_contra! high
    obtain ⟨_,yes,small⟩ := mem_filter.mp hz
    have acc := (B.spec p z (len z hz)).2.symm.trans yes
    have slow := miss z (len z hz) high acc
    have hi : (CM.U p.size+C+p.size : ℕ) ≤ T.cost z := by
      rw [show T = B.tree p from rfl,(B.clocks p z (len z hz)).2]
      omega
    change (T.cost z : ℚ) < (CM.U p.size : ℚ)+C+p.size at small
    exact small.not_ge (by exact_mod_cast hi)
  have card := marked.large_bad hp (scale_ne hp (by omega) K) hb (ordinary (by omega)) len low
  exact Credit.contradiction_of_budget (by omega) hc
    (sum_nonneg fun z _ => (EF.weight_pos z).le) (Credit.rare_sum len card) lower

end BitRace.Dispatch

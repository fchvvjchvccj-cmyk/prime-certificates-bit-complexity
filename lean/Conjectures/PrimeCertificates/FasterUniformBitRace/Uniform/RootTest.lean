import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Arithmetic
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Grid

namespace UniformPair.Flow

variable {I : Type} {B : I → ℕ} {G : I → Store} {n e : I → ℕ}

theorem root_le (n e : ℕ) (he : 0 < e) : Nat.nthRoot e n ≤ n :=
  (Nat.le_self_pow he.ne' _).trans ((Nat.le_nthRoot_iff he.ne').mp le_rfl)

/-- 逐位构造整数根。试填一位时只比较候选值的整数幂和原输入。 -/
theorem root_digit (n e k : ℕ) (he : 0 < e) :
    let u := 2 * high (Nat.nthRoot e n) (k+1)
    (if ((u+1)*2^k)^e ≤ n then u+1 else u) = high (Nat.nthRoot e n) k := by
  rw [high_succ]
  simp only [← Nat.le_nthRoot_iff he.ne', ← Nat.le_div_iff_mul_le (by positivity : 0 < 2^k),
    high]
  split <;> omega

theorem binRoot (a : Bin B G n) (b : Unary B G e) (h : ∀ i, 0 < e i) :
    Bin B G (fun i => Nat.nthRoot (e i) (n i)) := by
  have le (i : I) := Nat.size_le_size (root_le (n i) (e i) (h i))
  have run := descend (fun i k => high (Nat.nthRoot (e i) (n i)) k) a.len
    ((Bin.const 0).congr (fun i => (high_end (le i)).symm)) a.bound
    (fun i k _ => (Nat.size_le_size (high_le _ _)).trans (le i)) (by
      intro J u H k ext _ count old
      have lo := old.double
      have candidate := lo.succ.mul ((Bin.const 2).pow count)
      have good := (candidate.pow (ext.un b)).le (ext.bin a)
      apply (good.choose lo.succ lo).congr
      intro j
      simp only [decide_eq_true_eq]
      exact root_digit _ _ _ (h (u j)))
  exact run.congr (by simp [high_zero])

theorem unary_limit (a : Bin B G n) : Unary B G (fun i => limit (n i).size) := by
  have side := ((Unary.const 2).mul a.len).add (Unary.const 2)
  have sqr := side.mul side
  have m := (a.len.mul (side.add side)).mul (sqr.mul sqr)
  exact m.add (m.add (Unary.const 6))

end UniformPair.Flow

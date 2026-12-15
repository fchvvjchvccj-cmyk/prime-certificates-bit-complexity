import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Cyclic

namespace UniformPair.Reduced

open Finset

variable {r : ℕ}

/-- 固定输出和左输入后，右输入的下标在循环群中唯一。 -/
theorem index_iff (t i j : Fin r) :
    t.val = (i.val+j.val) % r ↔ j = t-i := by
  let : NeZero r := ⟨by have := t.isLt; omega⟩
  rw [← Fin.val_add, Fin.val_inj]
  exact ⟨fun h => by rw [h, add_comm, add_sub_cancel_right],
    fun h => by rw [h, add_comm, sub_add_cancel]⟩

def mulRow (n : ℕ) (x y : Row r) : Row r :=
  save fun t => (∑ i : Fin r, x i * y (t-i)) % n

theorem mulRow_eq (n : ℕ) (x y : Row r) : mulRow n x y = conv n x y := by
  funext t
  simp only [mulRow,conv,save_eq,index_iff]
  simp

/-- 一整行所枚举的下标对和原先枚举的三元组。这里只计算索引个数。 -/
theorem indices (r : ℕ) :
    Fintype.card (Fin r × Fin r) = r^2 ∧
    Fintype.card (Fin r × Fin r × Fin r) = r^3 := by
  simp [pow_succ, mul_assoc]

def rowPow {r : ℕ} (n : ℕ) (x : Row r) : ℕ → Vector ℕ r :=
  Nat.binaryRec (motive := fun _ => Vector ℕ r) (Vector.ofFn (lin n r 0 0))
    (fun b _ y =>
      let s := Vector.ofFn (mulRow n y.get y.get)
      if b then Vector.ofFn (mulRow n s.get x) else s)

theorem rowPow_eq (n : ℕ) (x : Row r) (m : ℕ) : rowPow n x m = vecPow n x m := by
  simp only [rowPow,vecPow,mulRow_eq]

def rowCheck (n r a : ℕ) := decide (rowPow n (lin n r a 1) n = Vector.ofFn (lin n r a n))

theorem rowCheck_spec {n : ℕ} (hn : 2 ≤ n) (hr : 0 < r) (a : ℕ) :
    rowCheck n r a = true ↔ Congruence n r a := by
  rw [rowCheck, rowPow_eq]
  exact check_spec hn hr a

end UniformPair.Reduced

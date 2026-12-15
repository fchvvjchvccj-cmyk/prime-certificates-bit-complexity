import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Cyclic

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

end UniformPair.Reduced

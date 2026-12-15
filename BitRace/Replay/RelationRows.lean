import BitRace.OctantRace

/-! Integer relations among units. The matrix and its adjugate occur
in the proof only. The numerical checks will use short unsigned rows. -/
namespace BitRace.Relations
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {G : Type} [CommGroup G]

def eval (x : I → G) (v : I → ℤ) := ∏ i, x i ^ v i

theorem add (x : I → G) (v w : I → ℤ) :
    eval x (v+w) = eval x v * eval x w := by
  simp only [eval,Pi.add_apply,zpow_add,prod_mul_distrib]

theorem scale (x : I → G) (a : ℤ) (v : I → ℤ) :
    eval x (a • v) = eval x v ^ a := by
  simp only [eval,Pi.smul_apply,smul_eq_mul,zpow_mul',prod_zpow]

omit [Fintype J] in
theorem sum_rows (x : I → G) (v : J → I → ℤ) (s : Finset J) :
    eval x (∑ j ∈ s, v j) = ∏ j ∈ s, eval x (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval]
  | insert j s hj ih => rw [sum_insert hj,prod_insert hj,add,ih]

theorem consequence {x : I → G} {A : Matrix J I ℤ}
    (rows : ∀ j, eval x (A j) = 1) (v : J → ℤ) :
    eval x (∑ j, v j • A j) = 1 := by
  rw [sum_rows]
  exact prod_eq_one fun j _ => by rw [scale,rows,one_zpow]

theorem linear {x : I → G} {A : Matrix J I ℤ}
    (rows : ∀ j, eval x (A j) = 1) (v : J → ℤ)
    {w : I → ℤ} (eq : ∀ i, ∑ j, v j * A j i = w i) : eval x w = 1 := by
  have h : ∑ j, v j • A j = w := by
    funext i
    rw [Finset.sum_apply]
    exact eq i
  rw [← h]
  exact consequence rows v

variable [DecidableEq I]

theorem single (x : I → G) (i : I) (a : ℤ) :
    eval x (fun k => if i = k then a else 0) = x i ^ a := by
  rw [eval,prod_eq_single i] <;> simp_all [eq_comm]

theorem annihilate {x : I → G} {A : Matrix I I ℤ}
    (rows : ∀ j, eval x (A j) = 1) (i : I) : x i ^ A.det = 1 := by
  rw [← single]
  apply linear rows (A.adjugate i)
  intro k
  change (A.adjugate * A) i k = _
  rw [Matrix.adjugate_mul,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  split <;> simp

theorem order_divides {x : I → G} {A : Matrix I I ℤ}
    (rows : ∀ j, eval x (A j) = 1) (i : I) :
    orderOf (x i) ∣ A.det.natAbs :=
  Int.natCast_dvd.mp (orderOf_dvd_iff_zpow_eq_one.mpr (annihilate rows i))

theorem forced {x : I → G} {A : Matrix I I ℤ}
    (rows : ∀ j, eval x (A j) = 1) {i : I} (live : x i ≠ 1)
    (prime : A.det.natAbs.Prime) : orderOf (x i) = A.det.natAbs :=
  ((Nat.dvd_prime prime).mp (order_divides rows i)).resolve_left
    (fun h => live (orderOf_eq_one_iff.mp h))

end BitRace.Relations

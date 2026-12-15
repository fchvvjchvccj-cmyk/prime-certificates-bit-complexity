import RaceGaussFinish

/-! 在任意交换群上用加法记号表示幂作用。可取模合数商环的单位群。 -/
namespace LucasPi
variable {G : Type*} [AddCommGroup G] (s : G →+ G) (cyc : ∀ x, s (s (s x)) = x)
def norm (x : G) := x + s x + s (s x)
def left (x : G) := x + x - s x
def right (x : G) := x + x - s (s x)
include cyc

theorem keep (x : G) : norm s (left s x) = norm s x ∧
    norm s (right s x) = norm s x ∧ norm s (x - s x) = 0 := by
  simp only [norm,left,right,map_add,map_sub,cyc]
  refine ⟨by abel,by abel,by abel⟩

theorem pair (x : G) (h : norm s x = 0) :
    right s (left s x) = 7 • x ∧ left s (right s x) = 7 • x := by
  simp only [right,left,map_add,map_sub,cyc]
  unfold norm at h
  rw [eq_neg_of_add_eq_zero_right h]
  constructor <;> abel

theorem back (x : G) (k : ℕ) : norm s ((left s)^[k] x) = norm s x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',(keep s cyc _).1,ih]

theorem forward (x : G) (h : norm s x = 0) (k : ℕ) :
    (left s)^[k] ((right s)^[k] x) = (7^k : ℕ) • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have aux (y : G) : norm s ((right s)^[k] y) = norm s y := by
      clear ih
      induction k with
      | zero => rfl
      | succ k a => rw [Function.iterate_succ_apply',(keep s cyc _).2.1,a]
    have mv (y : G) : (left s)^[k] (7 • y) = 7 • (left s)^[k] y := by
      clear ih aux
      induction k generalizing y with
      | zero => rfl
      | succ k a =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ k y,a]
        simp only [left,map_nsmul,smul_sub,smul_add]
    rw [Function.iterate_succ_apply (left s),Function.iterate_succ_apply' (right s),
      (pair s cyc _ ((aux x).trans h)).2,mv,ih,smul_smul,pow_succ']

theorem terminal (x z : G) (k : ℕ) (e : (left s)^[k] x = z)
    (hz : s z = z + z) (ord : (7:ℕ) • z = 0) :
    norm s x = 0 ∧ (7^k:ℕ) • x = (5^k:ℕ) • z := by
  have nz : norm s z = 0 := by
    rw [norm,hz,map_add,hz,←ord];abel
  have nr := (back s cyc x k).symm.trans ((congrArg (norm s) e).trans nz)
  refine ⟨nr,?_⟩
  induction k generalizing x with
  | zero => simpa using e
  | succ k ih =>
    rw [Function.iterate_succ_apply] at e
    have a := ih _ e ((keep s cyc x).1.trans nr)
    have g := congrArg (right s) a
    have mv (j : ℕ) (y : G) : right s (j • y) = j • right s y := by
      simp only [right,map_nsmul,smul_add,smul_sub]
    have rz : right s z = (5:ℕ) • z := by
      rw [right,hz,map_add,hz]
      calc
        _ = (5:ℕ) • z - (7:ℕ) • z := by abel
        _ = _ := by rw [ord,sub_zero]
    rw [mv,mv,(pair s cyc x nr).1,rz,smul_smul,smul_smul,←pow_succ,←pow_succ] at g
    exact g

omit cyc in
theorem localOrder {K : Type} [Field K] {y w : K} (k : ℕ) (hw : IsPrimitiveRoot w 7)
    (e : y^(7^k) = w^(5^k)) : orderOf y = 7^(k+1) := by
  rw [pow_succ,←BitRace.Coupled.restore (by positivity)
    (fun _ hp h => hp.dvd_of_dvd_pow h),e]
  exact (hw.pow_of_coprime _ ((by decide : Nat.Coprime 5 7).pow_left k)).eq_orderOf.symm

omit cyc in
theorem sizeProduct (a b c d e f : ℤ) :
    let h := fun x y z : ℤ => x^2+y^2+z^2-x*y-y*z-z*x
    h (a*d+b*f+c*e) (a*e+b*d+c*f) (a*f+b*e+c*d) = h a b c * h d e f := by
  dsimp; ring

omit cyc in
theorem optimal {y : G} (k d : ℕ) (o : addOrderOf y = 7^(k+1))
    (h : (7*d) • y = 0) : 7^k ∣ d := by
  have a := addOrderOf_dvd_of_nsmul_eq_zero h
  rw [o,pow_succ'] at a
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<7) a
end LucasPi

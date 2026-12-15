import tools.e3.ExtraFrozen

/-! 不固定间距的非三因子。由三次和分解构造随参数增长的伪装系数。 -/
namespace BitRace.Replay.Composite.ShapeTest.Beyond

open Stride Early
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop.Growing
variable {n p m b r s x h k : ℕ}


def base (k : ℕ) := 2^(3^k)
def coeff (k : ℕ) := base k ^ 2 + 1 - base k
def width (k : ℕ) := 3^k * coeff k
def number (k : ℕ) := rep (width k) 3

theorem large (k : ℕ) : 2 ≤ base k := by
  exact Nat.le_self_pow (by positivity) _

theorem sum (k : ℕ) : coeff k + base k = base k ^ 2 + 1 := by
  have := large k
  unfold coeff
  exact Nat.sub_add_cancel (by nlinarith)

theorem growth (k : ℕ) : k < 3^k ∧ 3^k ≤ width k := by
  have a := large k
  have b := sum k
  exact ⟨(Nat.lt_two_pow_self (n:=k)).trans_le (Nat.pow_le_pow_left (by decide) _),
    Nat.le_mul_of_pos_right _ (by nlinarith : 0 < coeff k)⟩

theorem base_lift (k : ℕ) : 3^(k+1) ∣ base k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [base,pow_succ 3 k,pow_mul,pow_succ',← base]
    exact (Nat.mul_dvd_mul_left 3 ih).trans
      (lift_three ((dvd_pow_self 3 (by omega : k+1 ≠ 0)).trans ih))

theorem product (k : ℕ) : (base k+1)*coeff k = base k ^ 3 + 1 := by
  have e := congrArg (fun x => (base k+1)*x) (sum k)
  nlinarith

theorem once (k : ℕ) : 3 ∣ coeff k ∧ ¬ 9 ∣ coeff k := by
  have a := (dvd_pow_self 3 (by omega : k+1 ≠ 0)).trans (base_lift k)
  obtain ⟨t,eq⟩ := a
  have e : coeff k + 9*t = 9*(t^2)+3 := by
    have := congrArg (fun x => x^2) eq
    nlinarith [sum k]
  omega

theorem total (k : ℕ) : width k*3 ∣ 2^(width k)+1 := by
  obtain ⟨j,e⟩ := (once k).1
  have odd : Odd j := by
    have even : 2 ∣ base k := dvd_pow_self 2 (by positivity)
    have ev2 := even.trans (dvd_pow_self (base k) (by decide : 2 ≠ 0))
    have := sum k
    exact Nat.odd_iff.mpr (by omega)
  have dv : width k*3 ∣ base k ^ 3 + 1 := by
    rw [← product,width,mul_right_comm,← pow_succ]
    exact Nat.mul_dvd_mul (base_lift k) dvd_rfl
  have exp : 2^(width k) = (base k ^ 3)^j := by rw [width,e,pow_mul,base,pow_mul]
  rw [exp]
  exact dv.trans (by simpa using odd.nat_add_dvd_pow_add_pow (base k ^ 3) 1)

theorem raw_eq (k : ℕ) : number k = raw [width k-1,width k-1] := by
  have eq := rep_eq (width k-1) 2
  rw [Nat.sub_add_cancel (by have := growth k;omega : 1 ≤ width k)] at eq
  exact eq.symm

theorem bits (k : ℕ) : (number k).size = 2*width k+1 := by
  rw [raw_eq,size_two]
  have := growth k
  omega

end BitRace.Replay.Composite.ShapeTest.Beyond

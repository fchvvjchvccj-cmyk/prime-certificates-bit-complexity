import BitRace.Replay.TriNumber

/-! Eliminate the earlier two parametric escape families, including the moving coefficient. Adapted from the joint repository at R0010,
ShapeTriple and BeyondSeed under tools/e3. -/
namespace BitRace.Replay.Composite.Ternary
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open Finset
variable {n p m b r s x h k g t j i : ℕ} {gs : List ℕ}

def gap (k : ℕ) := 19*3^(k+2)
def triple (k : ℕ) := rep (gap k) 3

theorem room (k : ℕ) : 3^k < gap k ∧ 171 ≤ gap k := by
  have : 0 < (3:ℕ)^k := by positivity
  rw [gap,pow_add]
  omega

theorem expands (h : ℕ) : rep h 3 = 2^h*(2^h+1)+1 := by
  simp [rep,Finset.sum_range_succ]
  ring

theorem triple_odd (k : ℕ) : Odd (triple k) := by
  obtain ⟨u,e⟩ := Nat.exists_eq_succ_of_ne_zero (show gap k ≠ 0 by have := room k;omega)
  rw [triple,expands,e,pow_succ',mul_assoc]
  exact ⟨_,rfl⟩

theorem triple_size (k : ℕ) : (triple k).size = 2*gap k + 1 := by
  have hi := (room k).2
  have pos := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : gap k ≠ 0)
  rw [triple,expands]
  apply Nat.le_antisymm
  · apply Nat.size_le.mpr
    rw [pow_succ,pow_mul']
    nlinarith
  · apply Nat.lt_size.mpr
    rw [pow_mul']
    nlinarith

theorem triple_comp (k : ℕ) : ¬(triple k).Prime := by
  intro hp
  have := restriction (show 0 < gap k by have := room k;omega) (by decide : 1 < 3)
    hp (by decide : Nat.Prime 19) (dvd_mul_of_dvd_left (dvd_mul_right 19 _) _)
  contradiction

theorem lift_three (dv : 3 ∣ x+1) :
    3*(x+1) ∣ x^3+1 := by
  have a : 3*(x+1) ∣ (x+1)^2*(x+1) := Nat.mul_dvd_mul (dv.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) dvd_rfl
  have e : (x+1)^2*(x+1) = x^3+1+3*(x+1)*x := by ring
  rw [e] at a
  exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp a

theorem fixed_gaps (k : ℕ) : detects (triple k) := by
  have hi := (room k).2
  have eq := rep_eq (gap k-1) 2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ gap k)] at eq
  refine ⟨gap k-1,eq.symm,?_⟩
  rw [power,Nat.sub_add_cancel (by omega : 1 ≤ gap k)]
  rintro ⟨a,same⟩
  have bad : 19 ∣ 3^a := by rw [← same,gap];exact dvd_mul_right _ _
  exact (show ¬ 19 ∣ 3 by decide) ((by decide : Nat.Prime 19).dvd_of_dvd_pow bad)

namespace Changing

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

theorem high (hk : 0 < k) : 3 < coeff k := by
  have p : 8 ≤ base k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 3 ≤ 3^k from Nat.le_self_pow hk.ne' _)
  nlinarith [sum k]

theorem not_power (hk : 0 < k) : ¬ power (width k-1) := by
  have pos : 0 < width k := by have := growth k;omega
  rw [power,Nat.sub_add_cancel pos]
  rintro ⟨a,eq⟩
  have big : 3^(k+1) < 3^a := by
    rw [← eq,width,pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (high hk) (by positivity)
  have low : k+2 ≤ a := by
    by_contra! small
    exact big.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  have div := pow_dvd_pow 3 low
  rw [← eq,width,pow_add] at div
  exact (once k).2 (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^k) div)

theorem caught (hk : 0 < k) : detects (number k) := by
  rw [raw_eq,exact_failed]
  exact not_power hk

theorem edge : number 0=73 ∧ ¬ detects (number 0) := by
  rw [raw_eq,exact_failed]
  exact ⟨by decide,not_not.mpr ⟨1,by decide⟩⟩

theorem unbounded (B : ℕ) :
    ∃ k, B < (number k).size ∧ detects (number k) ∧ ¬ (number k).Prime := by
  let k := B+1
  have door := caught (show 0 < k by omega)
  refine ⟨k,?_,door,safe door⟩
  rw [raw_eq]
  have eq := rep_eq (width k-1) 2
  rw [Nat.sub_add_cancel (show 1 ≤ width k by have := growth k;omega)] at eq
  change raw [width k-1,width k-1]=rep (width k) 3 at eq
  rw [eq,expands]
  have step : B ≤ width k := by have := growth k;omega
  exact Nat.lt_size.mpr ((Nat.pow_le_pow_right (by decide) step).trans (by
    have t := Nat.le_mul_of_pos_right (2^width k) (by positivity : 0 < 2^width k+1)
    omega))

end Changing

end BitRace.Replay.Composite.Ternary

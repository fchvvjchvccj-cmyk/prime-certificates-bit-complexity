import BitRace.Replay.OffsetDrift

/-! A bounded four-term product difference with prescribed linear
and constant coefficients. All offsets are small ordinary integers. -/
namespace BitRace.Offset

variable {H d r : ℤ}

structure Line (H d r : ℤ) where
  s : ℤ
  t : ℤ
  c : ℤ
  y : ℤ
  gap : s-t = d
  eq : s*y-t*c = r
  ts : H < t
  st : t < s
  top : s ≤ 4*H
  cx : 0 ≤ c
  cs : c < s
  yl : -H ≤ y
  yh : y ≤ H+t

/-- No extended gcd. The quotient k in the construction is also
the inverse of t modulo s. -/
def line (pos : 0 < d) (le : d ≤ H) (lo : -H^2 ≤ r) (hi : r ≤ H^2) : Line H d r := by
  let k := 2*H/d+1
  let s := k*d+1
  let t := s-d
  have div := Int.emod_add_mul_ediv (2*H) d
  have mod := Int.emod_nonneg (2*H) pos.ne'
  have less := Int.emod_lt_of_pos (2*H) pos
  have dist : s = 2*H-2*H%d+d+1 := by
    unfold s k
    rw [add_mul,one_mul,mul_comm (2*H/d) d]
    omega
  have ts : H < t := by unfold t;omega
  have st : t < s := by unfold t;omega
  have top : s ≤ 4*H := by omega
  have sp : 0 < s := by omega
  let c := (-k*r)%s
  let l := -((-k*r)/s)
  let y := (1-k)*r+t*l
  have cx : 0 ≤ c := Int.emod_nonneg _ sp.ne'
  have cs : c < s := Int.emod_lt_of_pos _ sp
  have cy : c = -k*r+s*l := by
    have := Int.emod_add_mul_ediv (-k*r) s
    unfold c l
    rw [mul_neg]
    omega
  have eq : s*y - t*c = r := by
    rw [cy]
    unfold y t s
    ring
  have low : -H ≤ y := by
    by_contra! bad
    have lt := mul_lt_mul_of_pos_left bad sp
    nlinarith [mul_nonneg (show 0 ≤ t by omega) cx, mul_nonneg (show 0 ≤ s-H by omega)
      (show 0 ≤ H by omega)]
  have high : y ≤ H+t := by
    by_contra! bad
    have lt := mul_lt_mul_of_pos_left bad sp
    nlinarith [mul_lt_mul_of_pos_left cs (show 0 < t by omega),
      mul_nonneg (show 0 ≤ s-H by omega) (show 0 ≤ H by omega)]
  exact ⟨s,t,c,y,by unfold t;ring,eq,ts,st,top,cx,cs,low,high⟩

structure Four where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  deriving DecidableEq

def Four.slope (w : Four) := w.a+w.b-(w.c+w.e)
def Four.constant (w : Four) := w.a*w.b-w.c*w.e

def Four.Small (H : ℤ) (w : Four) :=
  0 < w.a ∧ w.a ≤ 32*H ∧ 0 < w.b ∧ w.b ≤ 32*H ∧
  0 < w.c ∧ w.c ≤ 32*H ∧ 0 < w.e ∧ w.e ≤ 32*H

def Four.Distinct (w : Four) :=
  w.a ≠ w.b ∧ w.a ≠ w.c ∧ w.a ≠ w.e ∧ w.b ≠ w.c ∧ w.b ≠ w.e ∧ w.c ≠ w.e

namespace Line
variable (L : Line H d r)

def row (j : ℤ) : Four :=
  ⟨L.c+j*L.s+L.s,L.y+j*L.t,L.c+j*L.s,L.y+j*L.t+L.t⟩

theorem parameters (j : ℤ) :
    (L.row j).slope = d ∧ (L.row j).constant = r := by
  change ((L.c+j*L.s+L.s)+(L.y+j*L.t)-((L.c+j*L.s)+(L.y+j*L.t+L.t))) = _ ∧
    (L.c+j*L.s+L.s)*(L.y+j*L.t)-(L.c+j*L.s)*(L.y+j*L.t+L.t) = _
  constructor
  · linear_combination L.gap
  · linear_combination L.eq

theorem small {j : ℤ} (low : 1 ≤ j) (high : j ≤ 5) : (L.row j).Small H := by
  have t := L.ts
  have s := L.st
  have h := L.top
  have c := L.cx
  have u := L.cs
  have y := L.yl
  have z := L.yh
  have js := mul_le_mul_of_nonneg_right low (by omega : 0 ≤ L.s)
  have ks := mul_le_mul_of_nonneg_right high (by omega : 0 ≤ L.s)
  have jt := mul_le_mul_of_nonneg_right low (by omega : 0 ≤ L.t)
  have kt := mul_le_mul_of_nonneg_right high (by omega : 0 ≤ L.t)
  unfold Four.Small row
  dsimp
  omega

def diff (j : ℤ) := (L.c+j*L.s)-(L.y+j*L.t)

theorem diff_inj : Function.Injective L.diff := by
  intro i j eq
  have nz : L.s-L.t ≠ 0 := sub_ne_zero.mpr L.st.ne'
  apply mul_right_cancel₀ nz
  unfold diff at eq
  linear_combination eq

theorem choose : ∃ j : ℤ, 1 ≤ j ∧ j ≤ 5 ∧ (L.row j).Distinct := by
  let B : Finset ℤ := {0,-L.s,L.t-L.s,L.t}
  have card : B.card ≤ 4 := by
    unfold B
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
  have exists_good : ∃ j ∈ Finset.Icc (1:ℤ) 5, L.diff j ∉ B := by
    by_contra! none
    have count := Finset.card_le_card_of_injOn L.diff none L.diff_inj.injOn
    have exact_card : (Finset.Icc (1:ℤ) 5).card = 5 := by decide +kernel
    omega
  obtain ⟨j,hj,h⟩ := exists_good
  obtain ⟨low,high⟩ := Finset.mem_Icc.mp hj
  refine ⟨j,low,high,?_⟩
  have := L.ts
  have := L.st
  have := L.top
  simp only [B,Finset.mem_insert,Finset.mem_singleton,diff] at h
  simp only [Four.Distinct,row]
  omega

end Line
end BitRace.Offset

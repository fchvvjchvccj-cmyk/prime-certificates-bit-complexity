import tools.e3.ApexPair
namespace BitRace.Apex
open BitRace.OrbitGrid

theorem short {u v : ℚ} (hu : 0 ≤ u) (h : u+v ≤ 3/2) :
    4 ≤ 1455*(11*(2+u+v)+13*(1+u))-7*4202-6*2457-39260*u-20515*v := by
  linarith

theorem small : (0:ℚ) < 2*232*1000-(28/5-3/10+1/1000)*232*233-
    3/10*(999-232)*(999-232+1) := by norm_num

theorem lift {u v B H : ℚ} (hu : u ≤ 4/5) (hv : v ≤ 1/2)
    (hb : B ≤ 33/5) (hh : 2+2*u+3*v ≤ H) :
    1/25 ≤ branch 3 3 u v H B B 1 (1/5) := by
  unfold branch
  linarith

def cap : ℚ := 42139/6392

theorem wing {u w B : ℚ} (hb : B ≤ cap) (ht : 2*u+w ≤ cap-11/2) :
    (0 ≤ 125*8*(1+u)-1501*u-246*w-130*(B-1)) ∨
    (0 ≤ 124*8*(1+u)-1476*u-246*w-130*(B-1)) := by
  unfold cap at *
  rcases le_total u (8/17) with h|h
  · left
    linarith
  · right
    linarith

theorem gap {q z T J : ℚ} (hq : 0 ≤ q) :
    branch (7*q/4) q (2/5) (11/10) (9*q/4) 7 (7*q/2) z T +
    gain (7*q/4) q (2/5) 6 (7*q/2) z J ≤ -533*q/1760 := by
  unfold branch gain
  linarith only [mul_nonneg hq (sq_nonneg (T-3/14)),
    mul_nonneg hq (sq_nonneg (J-(7*z/30-7/40))),
    mul_nonneg hq (sq_nonneg (z-123/44))]

theorem gapQ {q z T : ℚ} (hq : 0 ≤ q) (hz : 0 ≤ z) (_ht : 0 ≤ T) (h : T ≤ 2) :
    direct (5*q/2) q (2/5) (1/10) q 6 (7*q) z T ≤ -q/8 := by
  unfold direct
  linarith only [mul_nonneg (mul_nonneg hq hz) (sub_nonneg.mpr h),
    mul_nonneg hq (sq_nonneg (z-27*T/8)),mul_nonneg hq (sq_nonneg T)]

end BitRace.Apex

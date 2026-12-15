import tools.e3.DeltaThree
import tools.e3.DeltaPack
namespace BitRace.Delta

theorem switch (k t S : ℚ) (p : 0≤k)
    (l : S≤2-2*t) (r : S≤1+(2+k)*t) :
    S≤2-2/(4+k) := by
  rw [le_sub_comm,div_le_iff₀ (by linarith : 0<4+k)]
  linarith [mul_le_mul_of_nonneg_left l (show 0≤2+k by linarith)]

theorem psi (a t : ℚ) (lo : 4/35≤a) (hi : a<1) (h : 2/3+a≤t) :
    7387/3075975 ≤ 4*a-2*t+(1+(2/3)^2)*t^2+(t-1/3)^2/(1-a) := by
  have p : 82/105≤t := by linarith
  have w : (t-1/3)^2/(1-4/35) ≤ (t-1/3)^2/(1-a) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  refine le_trans ?_ (add_le_add le_rfl w)
  norm_num
  nlinarith only [lo,p,sq_nonneg (t-82/105)]

theorem fiveLower (a b c d e : ℕ) (p : 2≤a)
    (h : min 6 (2+a)≤b) (i : min 8 (3+b)≤c)
    (j : min 10 (4+c)≤d) (k : d≤e) : 10≤e := by omega

end BitRace.Delta

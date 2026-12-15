import StarSame

/-! 三个带符号端点同时取整，不区分重复方向和重因子。 -/
namespace BitRace.Star

theorem stepBound {a q T : ℤ} (lo : T≤q) (pos : 4≤T)
    (err : |q-a|≤1) : 0≤a ∧ 4*a≤5*q := by
  rw [abs_le] at err
  omega

theorem roundProduct {a b c x y z T : ℤ} (pos : 4≤T)
    (lx : T≤x) (ly : T≤y) (lz : T≤z)
    (ex : |x-a|≤1) (ey : |y-b|≤1) (ez : |z-c|≤1) :
    T * |x*y*z-a*b*c|≤4*(x*y*z) := by
  obtain ⟨ap,ax⟩ := stepBound lx pos ex
  obtain ⟨bp,by'⟩ := stepBound ly pos ey
  have xp : 0≤x := by omega
  have yp : 0≤y := by omega
  have zp : 0≤z := by omega
  have tp : 0≤T := by omega
  have L : |x*y*z-a*b*c|≤y*z+a*z+a*b := by
    rw [show x*y*z-a*b*c=(x-a)*y*z+a*(y-b)*z+a*b*(z-c) by ring]
    apply le_trans (abs_add_le _ _)
    apply add_le_add
    · apply le_trans (abs_add_le _ _)
      simp only [abs_mul,abs_of_nonneg yp,abs_of_nonneg zp,abs_of_nonneg ap]
      have u := mul_le_mul_of_nonneg_right ex (mul_nonneg yp zp)
      have v := mul_le_mul_of_nonneg_right ey (mul_nonneg ap zp)
      linarith only [u,v]
    · rw [abs_mul,abs_of_nonneg (mul_nonneg ap bp)]
      simpa using mul_le_mul_of_nonneg_left ez (mul_nonneg ap bp)
  have i := mul_le_mul_of_nonneg_right lx (mul_nonneg yp zp)
  have j := mul_le_mul_of_nonneg_right ly (mul_nonneg ap zp)
  have k := mul_le_mul_of_nonneg_right lz (mul_nonneg ap bp)
  have l := mul_le_mul_of_nonneg_right ax (mul_nonneg yp zp)
  have m := mul_le_mul_of_nonneg_right by' (mul_nonneg ap zp)
  apply (mul_le_mul_of_nonneg_left L tp).trans
  linarith only [i,j,k,l,m,mul_nonneg (mul_nonneg xp yp) zp]

theorem nearest {s N F D v : ℤ} (big : 0 < s)
    (dl : 9*s^6≤10*D) (nu : N≤21*s^8)
    (tail : 20 * |N-F*D| ≤ s^6)
    (round : 240*s^2 * |N-v*D|≤4*N) :
    v=F ∧ 2 * |(v-F)*D| < D := by
  have cut : 20 * |N-v*D|≤7*s^6 := by
    by_contra! bad
    have g := mul_lt_mul_of_pos_left bad (show 0 < s^2 by positivity)
    linarith only [g,nu,round]
  have g : 2 * |(v-F)*D| < D := by
    rw [show (v-F)*D=(N-F*D)-(N-v*D) by ring]
    linarith only [dl,tail,cut,abs_sub (N-F*D) (N-v*D),show 0 < s^6 by positivity]
  have f := abs_lt.mp (show |(v-F)*D| < D by linarith [abs_nonneg ((v-F)*D)])
  exact ⟨sub_eq_zero.mp (Tri.gap (by omega) f.1 f.2),g⟩

end BitRace.Star

import RaceTwistProof

/-! 一般互素余类的四次捕获，小模数单式与两式联合排除。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Twist
open Quartic
variable {c : Vec} {m a b t N r : ℤ}

def fitsAt (c : Vec) (m r n : ℤ) :=
  n^2 ∣ c.1*m^4-c.2.1*m^3*r+c.2.2.1*m^2*r^2-c.2.2.2.1*m*r^3+c.2.2.2.2*r^4 ∧
  n ∣ c.2.1*m^3-2*c.2.2.1*m^2*r+3*c.2.2.2.1*m*r^2-4*c.2.2.2.2*r^3

theorem shiftCo (co : IsCoprime r m) (t : ℤ) : IsCoprime (r+m*t) m := by
  obtain ⟨x,y,e⟩ := co
  exact ⟨x,y-x*t,by linear_combination e⟩

theorem capture (h : fitsAt c m r N) (co : IsCoprime r m) (hd : r+m*t ∣ N)
    (hr : 0<r) (hm : 0 < m) (ha : 0<a) (lo : a≤t) (hi : t≤b)
    (small : height c a b≤a^2*m^2) : val c t=0 := by
  have dv : (r+m*t)^2 ∣ val c t := by
    apply ((shiftCo co t).pow (m:=2) (n:=4)).dvd_of_dvd_mul_left
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
    obtain ⟨q,hq⟩ := hd
    subst N
    refine ⟨q^2*x+q*y+c.2.2.1*m^2+c.2.2.2.1*m*(m*t-2*r)+
      c.2.2.2.2*((m*t)^2-2*r*m*t+3*r^2),?_⟩
    unfold val
    linear_combination hx + (r+m*t)*hy
  have ht : 0<t := by omega
  have e := (heightBound c ha lo hi).trans (mul_le_mul_of_nonneg_left small (sq_nonneg t))
  have lt : |val c t| < (r+m*t)^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0≤a^2 by positivity)
    apply lt_of_le_of_lt e
    rw [show t^2*(a^2*m^2)=a^2*(m*t)^2 by ring]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)) (by positivity)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv
  rw [←Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (sq_nonneg (r+m*t))]
  exact lt

def red (l : ℕ) (c : Vec) (x : ZMod l) : ZMod l :=
  c.1+c.2.1*x+c.2.2.1*x^2+c.2.2.2.1*x^3+c.2.2.2.2*x^4

theorem reduce {l : ℕ} (e : val c t=0) : red l c t=0 := by
  unfold red
  unfold val at e
  exact_mod_cast congrArg (fun v : ℤ => (v:ZMod l)) e

theorem single {l : ℕ} (h : ∀ x, red l c x≠0) (z : ℤ) : val c z≠0 :=
  fun e => h z (reduce e)

theorem both {l : ℕ} {g : Vec} (h : ∀ x, red l c x≠0 ∨ red l g x≠0)
    (e : val c t=0) (f : val g t=0) : False :=
  (h t).elim (fun k => k (reduce e)) (fun k => k (reduce f))

theorem bezout {l : ℕ} [Nontrivial (ZMod l)] {g : Vec} (u v : ZMod l → ZMod l)
    (h : ∀ x, u x*red l c x+v x*red l g x=1)
    (e : val c t=0) (f : val g t=0) : False := by
  have k := h t
  rw [reduce e,reduce f,mul_zero,mul_zero,add_zero] at k
  exact zero_ne_one k

end BitRace.OrbitEnd.Joint.SumGate.Twist

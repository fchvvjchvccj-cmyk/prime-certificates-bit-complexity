import tools.e3.SyncAll
namespace BitRace.Delta
def diff (x y z : ℤ) := (y*z-1)*(x*z-1)*(x*y-1)-(x^2-1)*(y^2-1)*(z^2-1)

theorem identity (x y z : ℤ) :
    2*diff x y z=(x-y)^2*(z^2-1)+(y-z)^2*(x^2-1)+(z-x)^2*(y^2-1) := by
  unfold diff
  ring

theorem below {x y z : ℤ} (h : 1<x) (i : x<y) (j : y<z) :
    0<diff x y z ∧ diff x y z<(y*z)^2 := by
  have p : 0<x := by omega
  have a : 0<x^2-1 := by nlinarith
  have b : 0<y^2-1 := by nlinarith
  have c : 0<z^2-1 := by nlinarith
  have ij : 0<(x-y)^2 := sq_pos_of_ne_zero (by omega)
  constructor
  · linarith [identity x y z,mul_pos ij c,mul_nonneg (sq_nonneg (y-z)) a.le,
      mul_nonneg (sq_nonneg (z-x)) b.le]
  have e : 0<y*z-x*z := sub_pos.mpr (mul_lt_mul_of_pos_right i (by omega))
  have f : 0<x*z-x*y := sub_pos.mpr (mul_lt_mul_of_pos_left j p)
  have u : diff x y z<(y*z-x*y)^2 := by
    unfold diff
    nlinarith only [mul_pos e f,ij,sq_nonneg (y-z),sq_nonneg (z-x)]
  exact u.trans (by nlinarith [show 0<x*y by exact mul_pos p (by omega)])

theorem complement {x t a b : ℤ}
    (ha : a ∣ x-1) (hb : b ∣ x+1) (da : a ∣ x*t-1) (db : b ∣ x*t+1) :
    a ∣ t-1 ∧ b ∣ t-1 := by
  constructor
  · convert dvd_sub da (dvd_mul_of_dvd_left ha t) using 1
    ring
  · convert dvd_sub (dvd_mul_of_dvd_left hb t) db using 1
    ring

theorem localPair {x t a b : ℕ} (one : 1≤x) (ha : a ∣ x-1) (hb : b ∣ x+1)
    (u : a ∣ t-1) (v : b ∣ t-1) :
    a*b ∣ 2*Nat.gcd (x^2-1) (t-1) := by
  have g : a.gcd b ∣ 2 := by
    have w := Nat.dvd_sub ((Nat.gcd_dvd_right a b).trans hb) ((Nat.gcd_dvd_left a b).trans ha)
    rwa [show x+1-(x-1)=2 by omega] at w
  have d : a.lcm b ∣ x^2-1 := by
    have e : x^2-1=(x-1)*(x+1) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le one
      rw [Nat.add_sub_cancel_left]
      exact Nat.sub_eq_of_eq_add (by ring)
    rw [e]
    exact (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)).trans (mul_dvd_mul ha hb)
  rw [← Nat.gcd_mul_lcm a b]
  exact mul_dvd_mul g (Nat.dvd_gcd d (Nat.lcm_dvd u v))

theorem divide {x y z a b c : ℤ} (ax : a ∣ x^2-1) (ay : b ∣ y^2-1) (az : c ∣ z^2-1)
    (bx : a ∣ y*z-1) (by' : b ∣ x*z-1) (bz : c ∣ x*y-1) :
    a*b*c ∣ diff x y z :=
  dvd_sub (mul_dvd_mul (mul_dvd_mul bx by') bz) (mul_dvd_mul (mul_dvd_mul ax ay) az)

theorem finiteGate {n Z U x X Y L : ℕ} (count : ℕ → ℕ) (mono : Monotone count)
    (cap : Z*U*x^2 < 8*n^2) (small : ∀ i, Z*U*i^2<8*n^2 → i^3≤n → i≤X)
    (lo : L≤x) (cube : x^3≤n) (cross : Z*count (n/x)<4*n*x*(x+1))
    (ceil : ∀ i, i≤X → i ∣ n → 0 < i → Y≤n/i) (fac : x ∣ n)
    (gate : X<L ∨ 4*n*X*(X+1)≤Z*count Y) : False := by
  have hx := small x cap cube
  rcases gate with bad|ok
  · omega
  have a := ceil x hx fac (show 0<x by
    by_contra! h
    simp [show x=0 by omega] at cross)
  exact (not_le.mpr cross) ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hx)
    (Nat.add_le_add_right hx 1)).trans (ok.trans (Nat.mul_le_mul_left _ (mono a))))

theorem three {x y z G Z U V : ℤ} (h : 1<x) (i : x<y) (j : y<z)
    (dvd : G ∣ diff x y z) (lo : Z*U≤8*G)
    (other : Z*V≤4*(x+1)*(x*z-1)*(x*y-1)) :
    Z*U*x^2<8*(x*y*z)^2 ∧ Z*V<4*(x*y*z)*x*(x+1) := by
  have e := below h i j
  have g := (Int.le_of_dvd e.1 dvd).trans_lt e.2
  have p : 0<x := by omega
  have a : 0<y := by omega
  have b : 0<z := by omega
  constructor
  · have w : Z*U<8*(y*z)^2 := by omega
    convert mul_lt_mul_of_pos_right w (show 0<x^2 by positivity) using 1
    ring
  · have w : 0<4*(x+1)*(x*z+x*y-1) := by
      have l : 0<x*z+x*y-1 := by nlinarith
      positivity
    exact other.trans_lt (by linarith)

/-- 三因子和五因子以上的整数门同时闭合。分流和计数来自前置协议。 -/
theorem finalGate {n P Z U X Y L V : ℕ} (count : ℕ → ℕ) (mono : Monotone count)
    (branches : ¬n.Prime →
      (∃ x, L≤x ∧ x ∣ n ∧ x^3≤n ∧ Z*U*x^2<8*n^2 ∧ Z*count (n/x)<4*n*x*(x+1)) ∨
      (∃ k : ℕ, 5≤k ∧ V*(P-1)^k≤P*n))
    (small : ∀ i, Z*U*i^2<8*n^2 → i^3≤n → i≤X)
    (ceil : ∀ i, i≤X → i ∣ n → 0 < i → Y≤n/i)
    (gate : X<L ∨ 4*n*X*(X+1)≤Z*count Y)
    (big : 4≤P) (five : P*n<V*(P-1)^5) : n.Prime := by
  by_contra bad
  rcases branches bad with ⟨x,l,d,c,h,a⟩|⟨k,h,u⟩
  · exact finiteGate count mono h small l c a ceil d gate
  · exact (not_le.mpr five) ((Nat.mul_le_mul_left V
      (Nat.pow_le_pow_right (by omega : 0<P-1) h)).trans u)

theorem pairedMargin (t a : ℚ) (h : 2/3+4/35≤t) (p : 4/35≤a) :
    7/10000 <
    2*(1599*t+1066*(2/3*t)+1035*(t-1/3))/4096-
    2*(1599*1600+1066*1067+(1-a)*1035*1036)/4096^2-(t-2*a) := by
  linarith

theorem first25 (u v : ℚ) :
    50246*(-8700+9651*u+10550*v-14273/4)+3663653*(7841-5278*u-5576*v-5082/4)+
    1868924*(-8957+10087*u+10647*v-14370/4)=1539809 := by ring

theorem first30 (u v : ℚ) :
    7575466*(17901-11151*u-12217*v-10682*3/10)+615882*(-18139+20573*u+22847*v-30690*3/10)+
    3426556*(-18351+20955*u+22903*v-30746*3/10)>0 := by linarith

end BitRace.Delta

import RaceDuoSupport

/-! 判别式的平方根只取一次。仅用实际因子大于缩放倍数，不需平方自由。 -/
namespace BitRace.Square
variable {n x y L t u F : ℕ}

def hit (n a : ℕ) : Prop := 1 < Nat.gcd n a ∧ Nat.gcd n a < n

theorem catchMul (hx : 1<x) (eq : n=x*y) {a : ℕ} (pa : 0<a) (lt : a<y) :
    hit n (a*x) := by
  have b := Nat.dvd_gcd (show x ∣ n from ⟨y,eq⟩) (dvd_mul_left x a)
  have p : 0<a*x := by positivity
  exact ⟨hx.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ p) b),
    (Nat.le_of_dvd p (Nat.gcd_dvd_right ..)).trans_lt
      (by rw [eq,mul_comm x];exact Nat.mul_lt_mul_of_pos_right lt (by omega))⟩

theorem recover (hx : 1<x) (hy : 1<y) (eq : n=x*y) (lp : 0<L)
    (tp : 0<t) (up : 0<u) (ax : 2*L*t<x) (ay : 2*L*u<y)
    {V δ : ℕ} (hv : V=L*(u*x+t*y))
    (hd : (δ:ℤ)=((L:ℤ)*(u*x-(t:ℤ)*y))^2) :
    hit n (V+Nat.sqrt δ) := by
  have r : (Nat.sqrt δ:ℤ)=|((L:ℤ)*(u*x-(t:ℤ)*y))| := by
    let z := ((L:ℤ)*(u*x-(t:ℤ)*y))
    have h : δ=z.natAbs^2 := by
      apply Int.ofNat_inj.mp
      rw [hd, Nat.cast_pow,Int.natCast_natAbs,sq_abs]
    rw [h,sq,Nat.sqrt_eq,Int.natCast_natAbs]
  rcases le_total ((t:ℤ)*y) ((u:ℤ)*x) with h|h
  · rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h))] at r
    have e : V+Nat.sqrt δ=2*L*u*x := by
      rw [hv];apply Int.ofNat_inj.mp;push_cast;rw [r];ring
    rw [e];exact catchMul hx eq (by positivity) ay
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))] at r
    have e : V+Nat.sqrt δ=2*L*t*y := by
      rw [hv];apply Int.ofNat_inj.mp;push_cast;rw [r];ring
    rw [e];exact catchMul hy (eq.trans (mul_comm ..)) (by positivity) ax

theorem oneRoot {s B D V δ z : ℤ} (hx : 1<x) (hy : 1<y) (eq : n=x*y) (lp : 0<L)
    (tp : 0<t) (up : 0<u) (big : 2*L+1<F)
    (ex : x=1+t*F) (ey : (y:ℤ)=s+u*F) (sg : -1 ≤ s)
    (b : B=L*(u+s*t+2*t*u*z)) (d : D=(t:ℤ)*u*L^2)
    (v : V=B+2*t*u*L*(F-z))
    (delta : δ=B^2-4*D*((1+t*z)*(s+u*z))) :
    hit n (V.toNat+Nat.sqrt δ.toNat) := by
  have ax : 2*L*t<x := by rw [ex];nlinarith
  have ay : 2*L*u<y := by
    have h := Nat.mul_le_mul_right u big
    have h' : ((2*(L:ℤ)+1)+1)*u≤(F:ℤ)*u := by exact_mod_cast h
    have p : (0:ℤ)<u := by exact_mod_cast up
    apply Int.ofNat_lt.mp
    push_cast
    linarith
  have w : (x:ℤ)=1+(t:ℤ)*F := by exact_mod_cast ex
  have a : V=(L:ℤ)*(u*x+(t:ℤ)*y) := by rw [v,b,w,ey];ring
  have c : δ=((L:ℤ)*(u*x-(t:ℤ)*y))^2 := by rw [delta,b,d,w,ey];ring
  apply recover hx hy eq lp tp up ax ay
  · apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (by rw [a];positivity)]
    exact_mod_cast a
  · rw [Int.toNat_of_nonneg (by rw [c];positivity),c]

end BitRace.Square

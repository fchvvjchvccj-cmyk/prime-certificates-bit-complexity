import SqBlock
namespace BitRace.Sq
variable {R : Type*} [CommRing R]

theorem tensor {u v a b c d e f : ℕ} (i : a+b=c+u) (j : d+e=f+v)
    (p : u≤1) (q : v≤1) :
    (2^a*3^d)*(2^b*3^e)=(2^u*3^v)*(2^c*3^f) ∧ 2^u*3^v≤6 := by
  constructor
  · rw [mul_mul_mul_comm,←pow_add,←pow_add,i,j,pow_add,pow_add];ring
  · interval_cases u <;> interval_cases v <;> decide

theorem folded (H z : R) (eq : H^4+1=H^2) :
    H^4*z=H^2*z-z ∧ H^6*z= -z := by
  constructor
  · linear_combination z*eq
  · linear_combination z*(H^2+1)*eq

theorem carry {R W p D B t z : ℤ} (pr : 1≤p) (rr : 6≤R)
    (w : W=600*p*R) (base : 2*W+2≤B) (slot : B≤D)
    (lo : -W≤z) (hi : z<D+W) (extra : |t|≤252*p*R*B) :
    |(R*z+t)/D|≤300*p*R := by
  have pw : 600*R≤W := by nlinarith
  have d : 0<D := by omega
  have b : 0≤B := by omega
  have m := mul_le_mul_of_nonneg_left slot (mul_nonneg (by omega) (by omega) : 0≤p*R)
  have n := mul_le_mul_of_nonneg_left (show 2*W≤D by omega) (show 0≤R by omega)
  have v := mul_le_mul_of_nonneg_right (show R≤p*R by nlinarith) d.le
  rw [abs_le] at extra ⊢
  constructor
  · rw [Int.le_ediv_iff_mul_le d]
    nlinarith [mul_le_mul_of_nonneg_left lo (show 0≤R by omega)]
  have h : (R*z+t)/D<300*p*R+1 := by
    rw [Int.ediv_lt_iff_lt_mul d]
    nlinarith [mul_le_mul_of_nonneg_left hi.le (show 0≤R by omega)]
  omega

theorem weak {N W B S Z V : ℤ} (e : N=V^2-V+1) (l : 4≤V) (b : 2*W+2≤B)
    (s : 0≤S) (g : S*(B-1)≤V^2) (lo : -W*S≤Z) (hi : Z≤V^2-1+W*S) :
    -N<Z ∧ Z<2*N := by
  constructor <;> nlinarith

theorem reflect (z y u v s : R) :
    y*(z*u-s*z*v)+(u+s*z^2*v)=(1+z*y)*u-s*z*(y-z)*v := by ring

theorem eta (z D r A B : R) (h : D*r+z*r^2+A*r+B=0) :
    D^2*(z*r)*(D+z*r)+A*D^2*(z*r)+z*B*D^2=0 := by
  linear_combination z*D^2*h

theorem low {S : Type*} [CommRing S] (p x y u v a b : S) (n : ℕ)
    (h : y=x^n-p*a) (j : v=u^n-p*b) (e : x=u) (t : a=b) : y=v := by
  rw [h,j,e,t]

theorem ledger {H B D c u : ℕ} (s : H=24*u) (d : B ∣ D)
    (x : R) (o : x^(H^2*B)=1) (j : ℕ) :
    (x^(H*D*(c+24*j)))^u=(x^(H*D*c))^u := by
  obtain ⟨m,rfl⟩ := d
  rw [mul_add,pow_add,mul_pow,←pow_mul x _ u,←pow_mul,
    show H*(B*m)*(24*j)*u=H^2*B*(m*j) by rw [s];ring,pow_mul x (H^2*B),o,one_pow,mul_one]

theorem tight {R W p D t z : ℤ} (pr : 4≤p) (rr : 6≤R)
    (w : W=56*p*R) (slot : 2*W+2≤D)
    (lo : -W≤z) (hi : z<D+W) (extra : |t|≤27*p*R*D) :
    |(R*z+t)/D|≤28*p*R := by
  have pw : 224*R≤W := by nlinarith
  have d : 0<D := by omega
  have n := mul_le_mul_of_nonneg_left (show 2*W≤D by omega) (show 0≤R by omega)
  have v := mul_le_mul_of_nonneg_right (show 4*R≤p*R by nlinarith) d.le
  rw [abs_le] at extra ⊢
  constructor
  · rw [Int.le_ediv_iff_mul_le d]
    nlinarith [mul_le_mul_of_nonneg_left lo (show 0≤R by omega)]
  have h : (R*z+t)/D<28*p*R+1 := by
    rw [Int.ediv_lt_iff_lt_mul d]
    nlinarith [mul_le_mul_of_nonneg_left hi.le (show 0≤R by omega)]
  omega

theorem nextWidth {x y z a b e f : ℕ} (u : x*y=e*z) (v : x*a*y=f*(z*b))
    (zp : 0<z) (sm : f≤6) : e*a≤6*b := by
  apply le_of_mul_le_mul_left _ zp
  calc z*(e*a) = f*(z*b) := by rw [←v,←mul_assoc,mul_comm z,←u];ring
       _ ≤ z*(6*b) := by nlinarith [Nat.mul_le_mul_right (z*b) sm]

end BitRace.Sq

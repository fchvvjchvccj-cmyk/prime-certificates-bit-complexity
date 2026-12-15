import RayCut
/-! 精确中点误差及截断换元的代数核心。 -/
namespace BitRace.Mid

theorem halve {u v w a c z d : ℚ}
    (l : 2*a ≤ u+w+2*d) (r : 2*c ≤ w+v+2*d) (j : 2*z ≤ a+c+2*d) :
    z-(u+v)/2  ≤  (w-(u+v)/2)/2+2*d := by linarith

theorem phase {b x y z E t : ℚ} (h : b ≤ 4*E+4*t) (q : 0 ≤ t)
    (s : x ≤ b/2+2*(E+t/4)) (s' : y ≤ x/2+2*(E+t/4)) (m : z ≤ y) :
    z ≤ 4*E+2*t := by linarith

theorem descend {b w n : ℚ} (p : 2 ≤ n) (h : w ≤ b/2+n^2/4+1) :
    w/(n/2)+n/2+2-2/(n/2) ≤ b/n+n+2-2/n := by
  have u : 0<n := by linarith
  field_simp
  linarith

theorem path {t l i j : ℕ} (e : j ≤ i+6) (w : i ≤ t+6*l) :
    (t+6*l-i)+(i+6-j)+j=t+6*(l+1) := by omega

variable {R : Type*} [CommRing R]

theorem translate (c v a b y s : R) (p : s^2=b+a*v-v^2) :
    let u := s*y-v
    c*u+c*v=c*s*y ∧ u^2+a*u-b=s^2*(y^2-1)+(a-2*v)*s*y := by
  dsimp
  constructor
  · ring
  · linear_combination p

theorem denom (j r l : R) :
    j^2*l+r*j-1=Ray.modulus j r l := rfl

theorem joint (u v c d e f : R) :
    (c+d*u)*(e+f*v)-(c+d*v)*(e+f*u)=(v-u)*(c*f-d*e) := by ring

theorem exactFactor {x q j y : ℤ} {m : ℕ} (unit : IsCoprime j q)
    (eq : j*x=q^m*y) (k : ℕ) (u : k ≤ m) : q^k ∣ x := by
  have cop : IsCoprime (q^k) j := unit.symm.pow_left
  apply cop.dvd_of_dvd_mul_left
  rw [eq]
  exact dvd_mul_of_dvd_left (pow_dvd_pow q u) _

theorem branch [IsDomain R] {t h x : R} (e : h^4+1=h^2) (b : h=3*t^2)
    (p : x^24= -1) : ∃ i : ℕ, i<12 ∧ x^2=Ray.root t h^(2*i+1) :=
  Ray.listCover e b (by rw [←pow_mul]; exact p)

end BitRace.Mid

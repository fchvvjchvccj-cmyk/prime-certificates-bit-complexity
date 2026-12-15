import tools.e3.JointAlgebra
namespace BitRace.Joint

def triangle (a : ℕ) := (3*a*(a+1)/2, a*(3*a*(a+1)/2),
    (a-1)*(3*a*(a+1)/2)/3,a*(a+2)*(2*a+5)/24)

def trap (m L a b : ℕ) :=
  let n := m*L+m*(m-1)/2
  let y := L*m*(m-1)/2+m*(m-1)*(2*m-1)/6
  (n,((L-1)*n+y)/2,y,(L+m-1)*a*(a+1)/2-a*(a+1)*(a-1)/6,m*b*(b+1)/2)

theorem counts : triangle 16=(408,6528,2040,444) ∧ triangle 20=(630,12600,3990,825) ∧
    trap 17 22 6 6=(510,7599,4488,763,357) ∧ trap 21 28 8 8=(798,15148,8750,1644,756) :=
  by decide +kernel

theorem cutoff (u v : ℚ) (v0 : 0≤v) :
    (-2256+2040*(u+v)-2484/50≥156/100 ∨ 1697-1479*u-1428*v-1120/50≥1851/1000) ∧
    (-4320+3990*(u+v)-4815/10≥246/100 ∨ 3108-2380*u-2366*v-2400/10≥248/100) := by
  constructor
  · by_cases h : 1131/1000≤u+v
    · left; linarith
    right; linarith
  by_cases t : 1204/1000≤u+v
  · left; linarith
  right; linarith

theorem combine (u v : ℚ) :
    347882*(-1829+1745*u+2153*v-2978/10)+741674*(1376-1010*u-1304*v-1099/10)+
    100950*(-1673+1407*u+2161*v-2986/10)=1249938/10 := by ring

theorem reverseCoeffs (P N X V : ℚ) (d r a k q h J : ℕ) (sum : d+h=J)
    (bound : J+a≤q) (hr : r≤h) (hn : N≠0) (hp : P≠0) :
    P^q*((-X/P)^r*(-N*V/P)^(h-r)*(N/P)^a)/N^k =
    (-1)^h*X^r*V^(h-r)*P^(q-J-a)*(P^d)*(N^(a+(h-r))/N^k) := by
  rw [div_pow,div_pow,div_pow,neg_eq_neg_one_mul X,neg_eq_neg_one_mul N,
      mul_pow,mul_pow,mul_pow,pow_add]
  have eq : P^q=P^(q-J-a)*P^d*P^r*P^(h-r)*P^a := by
    simp only [← pow_add]
    congr 1; omega
  have es : (-1:ℚ)^h=(-1)^r*(-1)^(h-r) := by rw [← pow_add,Nat.add_sub_of_le hr]
  rw [eq,es]
  field_simp
end BitRace.Joint

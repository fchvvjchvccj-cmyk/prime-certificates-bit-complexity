import LucasProjection

/-! 缩放只在底环中发生，不能因某次读数非零就认为乘子是单位。 -/
namespace LucasScale
variable {K : Type*} [CommRing K]

def reduce (t a b c d e : K) : K × K × K :=
  (a+d+t*e,b+(t+3)*d+(t^2+3*t+1)*e,c+t*d+(t^2+t+3)*e)

def sq (t a b c : K) := reduce t (a*a) (2*a*b) (b*b+2*a*c) (2*b*c) (c*c)

theorem four (a b c : K) :
    let p := c*c
    let q := b*(a+4*c)
    let r := a*(2*a-b)
    let s := (a+b+4*c)*(b+2*c)
    (r+q+2*p,4*q+10*p,2*(s-q-3*p)) =
      (2:K) • sq 1 a b c := by
  simp [sq,reduce,Prod.smul_mk,smul_eq_mul]
  constructor <;> first | ring1 | constructor <;> ring1

theorem general (t a b c : K) :
    let p := c*c
    let q := b*(a+(t+3)*c)
    let r := a*((t+3)*a-2*b)
    let s := (a+b+(3*t+1)*c)*(b+2*c)
    let y := sq t a b c
    (r+2*q+t*(t+3)*p,2*q+(t^2+3*t+1)*p,s-q+(t^2-5*t+1)*p) =
      ((t+3)*y.1,y.2.1,y.2.2) := by
  simp [sq,reduce]
  constructor <;> first | ring1 | constructor <;> ring1

theorem five (t a b c x y z : K) :
    let u := a*x
    let v := (a+b+c)*(x+y+z)
    let w := (a-b+c)*(x-y+z)
    let h := (a+2*b+4*c)*(x+2*y+4*z)
    let e := c*z
    let s := v+w-2*u-2*e
    let d := v-w
    let g := h-u-16*e-2*s-d
    reduce t (6*u) (3*d-g) (3*s) g (6*e) =
      (6:K) • reduce t (a*x) (a*y+b*x) (a*z+b*y+c*x) (b*z+c*y) (c*z) := by
  simp [reduce,Prod.smul_mk,smul_eq_mul]
  constructor <;> first | ring1 | constructor <;> ring1

theorem sparse (a b d c : K) :
    reduce 1 (a*c) (a+b*c) (b+d*c) d 0 = (c*a+d,c*b+a+4*d,c*d+b+d) := by
  simp [reduce]
  constructor <;> first | ring1 | constructor <;> ring1

theorem evaluate (t x a b c d e : K) (hx : x^3=t*x^2+(t+3)*x+1) :
    let y := reduce t a b c d e
    y.1+y.2.1*x+y.2.2*x^2 = a+b*x+c*x^2+d*x^3+e*x^4 := by
  dsimp [reduce]
  linear_combination -(d+e*x+e*t)*hx

theorem shifted (k t x : K) (ht : t = -3-k) :
    (-1-x)^3-k*(-1-x)^2-(k+3)*(-1-x)-1 = -(x^3-t*x^2-(t+3)*x-1) := by
  rw [ht]; ring

theorem minor (r s a b c d : K) :
    r*a*(s*d)-r*b*(s*c)=r*s*(a*d-b*c) := by ring

theorem invariant (r z : K) (u : IsUnit r) : r*z = 0 ↔ z = 0 :=
  ⟨fun h => u.mul_left_cancel (by simpa using h : r*z=r*0),by intro h;rw [h,mul_zero]⟩

theorem scaleProduct {ι : Type*} (S : Finset ι) (r z : ι → K)
    (hu : ∀ i ∈ S, IsUnit (r i)) (e : ℕ) :
    (∏ i ∈ S, r i * z i)^e = 0 ↔ (∏ i ∈ S, z i)^e = 0 := by
  rw [Finset.prod_mul_distrib,mul_pow]
  exact invariant _ _ ((IsUnit.prod_iff.mpr hu).pow _)

theorem step (a b r s h : K) (hr : IsUnit r) (hs : IsUnit s) (hh : IsUnit h) :
    ∃ k : K, IsUnit k ∧ h*((r*a)*(s*b)) = k*(a*b) :=
  ⟨h*r*s,(hh.mul hr).mul hs,by ring⟩

theorem conjugate {L : Type*} [CommRing L] [Algebra K L]
    (σ : L →ₐ[K] L) (r : K) (u : L) : σ (r • u) = r • σ u :=
  map_smul σ r u

end LucasScale

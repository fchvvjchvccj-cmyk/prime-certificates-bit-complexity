import RaceSquareCore

/-! 允许常数项、线性项和合数分解的第二个符号为负。 -/
namespace BitRace.Square

def test (n M : ℕ) (a c h d : ℤ) : Prop :=
  let B := c-h^2/(4*d)
  let V := B+h*M+2*d*(M:ℤ)^2
  hit n (V.toNat+Nat.sqrt (B^2-4*d*a).toNat)

theorem four {n M F x y t u L : ℕ} {s a z : ℤ}
    (hx : 1<x) (hy : 1<y) (eq : n=x*y) (lp : 0<L)
    (tp : 0<t) (up : 0<u) (big : 2*L+1<F)
    (ex : x=1+t*F) (ey : (y:ℤ)=s+u*F) (sg : -1 ≤ s)
    (shape : (F:ℤ)=L*(M:ℤ)^2+a*M+z) :
    let C := (t:ℤ)*u
    let H := u+s*t+2*C*z
    let d := C*L^2
    let h := 2*C*a*L
    let c := L*H+C*a^2
    let b := a*H
    let w := (1+t*z)*(s+u*z)
    (n:ℤ)=w+b*M+c*(M:ℤ)^2+h*(M:ℤ)^3+d*(M:ℤ)^4 ∧
      test n M w c h d := by
  intro C H d h c b w
  have hp : 0<4*d := by unfold d C;positivity
  have drop : c-h^2/(4*d)=L*H := by
    have e : h^2=4*d*(C*a^2) := by unfold h d;ring
    rw [e,Int.mul_ediv_cancel_left _ (ne_of_gt hp)]
    unfold c;ring
  constructor
  · rw [eq,ex];push_cast;rw [ey,shape];unfold w b c h d H C;ring
  · unfold test
    dsimp only
    rw [drop]
    apply oneRoot (z:=z) (B:=L*H) (D:=d) hx hy eq lp tp up big ex ey sg
    · unfold H C;ring
    · rfl
    · rw [shape];unfold h d C;ring
    · rfl

theorem six (s a b z t u L M : ℤ) :
    let C := t*u
    let D := C*L^2
    let H := u+s*t+2*C*z
    let f := L*M^3+a*M^2+b*M+z
    let c := L*H+2*C*a*b
    let h := 2*C*b*L+C*a^2
    let j := 2*C*a*L
    let q := 2*C*b*L
    (1+t*f)*(s+u*f)=(1+t*z)*(s+u*z)+b*H*M+(a*H+C*b^2)*M^2+
      c*M^3+h*M^4+j*M^5+D*M^6 ∧
    4*D*q=4*D*h-j^2 ∧ 4*D*(L*H)=4*D*c-2*j*q ∧
    L*H+q*M+j*M^2+2*D*M^3=L*(u+s*t+2*C*f) := by
  dsimp only
  constructor
  · ring
  exact ⟨by ring,by ring,by ring⟩

end BitRace.Square

import LucasScale

/-! 任意首一三次关系下的无分母四乘积平方。 -/
namespace LucasExactSquare
variable {K : Type*} [CommRing K]

theorem exactFour (t u v a b c : K) :
    let p := c*c
    let q := b*(a+u*c)
    let h := (u-2*v)*c
    let r := (a+h)*(a-b-h)
    let s := (a+b+(2*t+u-2)*c)*(b+2*c)
    (r+q+((u-2*v)^2+t*v)*p,2*q+(t*u+v)*p,s-q+(t^2-u-4*t+4)*p) =
      (a^2+2*v*b*c+t*v*c^2,2*a*b+2*u*b*c+(t*u+v)*c^2,
        b^2+2*a*c+2*t*b*c+(t^2+u)*c^2) := by
  dsimp
  ext <;> ring

theorem eval (t u v a b c x : K) (hx : x^3=t*x^2+u*x+v) :
    (a^2+2*v*b*c+t*v*c^2)+(2*a*b+2*u*b*c+(t*u+v)*c^2)*x+
      (b^2+2*a*c+2*t*b*c+(t^2+u)*c^2)*x^2 = (a+b*x+c*x^2)^2 := by
  linear_combination -(2*b*c+c^2*(x+t))*hx

theorem shanks (t a b c : K) :
    let p := c*c
    let q := b*(a+(t+3)*c)
    let r := (a+(t+1)*c)*(a-b-(t+1)*c)
    let s := (a+b+(3*t+1)*c)*(b+2*c)
    let z := (t^2+3*t+1)*p
    (r+q+z,2*q+z,s-q+(t^2-5*t+1)*p) = LucasScale.sq t a b c := by
  dsimp [LucasScale.sq,LucasScale.reduce]
  ext <;> ring

theorem dynamicSix (t a b c : K) :
    let h := t*c
    let w := h+c
    let p := w*w
    let d := h*c
    let q := b*(a+h+3*c)
    let r := (a+w)*(a-b-w)
    let s := (a+b+3*h+c)*(b+2*c)
    (r+q+(p+d),2*q+(p+d),s-q+(p-7*d)) = LucasScale.sq t a b c := by
  dsimp [LucasScale.sq,LucasScale.reduce]
  ext <;> ring

end LucasExactSquare

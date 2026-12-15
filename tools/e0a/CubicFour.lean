import CubicImage

/-! LucasExactSquare.shanks 在零参数的特化，以及不改变缩放的六乘积。 -/
namespace BitRace.CubicGate.Actual.Parts
variable {K : Type*} [CommRing K]

theorem fourZero (a b c : K) :
    let p := c*c
    let q := b*((a+c)+2*c)
    let r := (a+c)*(a-b-c)
    let s := (a+c+b)*(b+2*c)
    (r+q+p, 2*q+p, s-q+p) = (a*a+2*b*c,2*a*b+c*c+6*b*c,2*a*c+b*b+3*c*c) := by
  dsimp
  ext <;> ring

theorem sixZero (a b c x y z : K) :
    let d := (a+b)*(x+y)-a*x-b*y
    let e := (a+c)*(x+z)-a*x-c*z
    let f := (b+c)*(y+z)-b*y-c*z
    (a*x+f,d+c*z+3*f,e+b*y+3*(c*z)) =
      (a*x+b*z+c*y,a*y+b*x+c*z+3*(b*z+c*y),a*z+b*y+c*x+3*(c*z)) := by
  dsimp
  ext <;> ring

end BitRace.CubicGate.Actual.Parts

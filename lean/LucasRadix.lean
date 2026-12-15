import LucasBraidSum

/-! 稀疏基底平方、半迹和五倍幂。恒等式不要求底环约化。 -/
namespace LucasRadix
open BitRace.Hidden LucasTwoGate
variable {R : Type} [CommRing R]

theorem two (x y z d h : R) (hz : z^2+2*h*z=d) :
    (x+y*z)^2 =
    let c := x-h*y
    let a := d+h^2
    let p := c*y
    (c+y)*(c+a*y)+(2*h-1-a)*p+2*p*z := by
  dsimp
  linear_combination y^2*hz

theorem exact (x y f d : R) :
    x*(f*x+2*d*y)-d*(y*(2*x-f*y))=f*(x^2+d*y^2) := by ring

def halfSeven (t : R) : R :=
  let r := t^2
  let s := (r+t)^2
  let u := (r-t)^2
  (s-u)*(8*(s+u)-44*r+14)-7*t

theorem seven (t : R) : 2*halfSeven t = D (2*t) 7 := by
  simp only [halfSeven,D]
  ring

theorem steps (t : R) (i : ℕ) :
    2*(halfSeven^[i] t)=timesD (2*t) 7 i := by
  induction i with
  | zero => rfl
  | succ i h =>
    rw [Function.iterate_succ_apply',seven,h,timesD]

theorem five (x y : R) (n : x^2-3*y^2=1) :
    x*(16*(x^2)^2-20*x^2+5)=x^5+30*x^3*y^2+45*x*y^4 ∧
    y*(16*(x^2)^2-12*x^2+1)=5*x^4*y+30*x^2*y^3+9*y^5 := by
  constructor
  · linear_combination (15*x^3+15*x*y^2-5*x)*n
  · linear_combination (11*x^2*y+3*y^3-y)*n

theorem fold (d f z a b A B : R) (hz : z^2+f*z=d) :
    (a+z*A)+(b+z*B)*z=(a+d*B)+(A+b-f*B)*z := by
  linear_combination B*hz

end LucasRadix

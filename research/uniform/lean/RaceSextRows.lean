import RaceSextTower

/-! 加权和的进位、逼近余项和短幂碰撞。 -/
namespace BitRace.Sext
variable {A i j N x y a b t X h k l E U V w : ℤ}

theorem carry (left : x=1+A*i) (right : y=1+A*j) (pair : N=x*y) (step : a=b+A*t) :
    a*x+b*y = a+b*N+A^2*(t*i-b*i*j) := by
  rw [pair,left,right,step]
  ring

theorem errorTerm (pair : N=x*y) :
    x*X^2*(a*x+b*y)-x*X*(a*X^2+b*N) =
    x*(x-X)*(a*X^2-b*N)+b*N*(x-X)^2 := by
  rw [pair]
  ring

theorem weight (left : E ∣ x-U) (right : E ∣ y-V)
    (row : a*x+b*y=w+h*k) (step : IsCoprime E h)
    (shift : E ∣ a*U+b*V-w-h*l) : E ∣ k-l := by
  apply step.dvd_of_dvd_mul_left
  rw [show h*(k-l)=(a*U+b*V-w-h*l)+a*(x-U)+b*(y-V) by linear_combination -row]
  exact dvd_add (dvd_add shift (dvd_mul_of_dvd_right left _)) (dvd_mul_of_dvd_right right _)

theorem restore (row : a*x+b*y=w+h*k) (pair : N=x*y) :
    a*x^2-(w+h*k)*x+b*N=0 := by rw [←row,pair]; ring

theorem directionPair (pair : N=x*y) (left : E ∣ x-U) (inv : E ∣ U*V-N)
    (unit : IsCoprime E U) : E ∣ y-V := by
  apply unit.dvd_of_dvd_mul_left
  rw [show U*(y-V)= -((x-U)*y+(U*V-N)) by rw [pair]; ring]
  exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left left _) inv)

theorem modSix (pa : 6 ∣ A) (rel : t=A*(i*j)+i+j)
    (lft : 6 ∣ i-t*k) : 6 ∣ i*j-t^2*k*(1-k) := by
  have h : 6 ∣ j-t*(1-k) := by
    rw [show j-t*(1-k)= -(A*(i*j)+(i-t*k)) by rw [rel]; ring]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left pa _) lft)
  rw [show i*j-t^2*k*(1-k)=(i-t*k)*j+t*k*(j-t*(1-k)) by ring]
  exact dvd_add (dvd_mul_of_dvd_left lft _) (dvd_mul_of_dvd_right h _)

#print axioms carry
#print axioms errorTerm
#print axioms weight
#print axioms restore
#print axioms directionPair
#print axioms modSix
end BitRace.Sext

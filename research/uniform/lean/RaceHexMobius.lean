import RaceHexProjection

/-! 六次分式线性族。交叉相乘后不需要选取六次单位根。 -/
namespace BitRace.Hex
variable {K : Type} [CommRing K]
def sextic (t x : K) := x^6-6*t*x^5+15*(t-1)*x^4+20*x^3-15*t*x^2+6*(t-1)*x+1
def den (x : K) := -3*x*(x-1)*(2*x-1)*(x-2)*(x+1)

theorem cross (r t x : K) (h : r^2-r+1=0) :
    (t-(1-r))*(x-r)^6-(t-r)*(x-(1-r))^6=(2*r-1)*sextic t x := by
  have f : r^2=r-1 := by linear_combination h
  have g : r^3= -1 := by linear_combination (r+1)*h
  have i : r^4= -r := by linear_combination (r^2+r)*h
  have j : r^5=1-r := by linear_combination (r^3+r^2-1)*h
  have k : r^6=1 := by rw [show 6=3*2 by decide,pow_mul,g];ring
  have m : r^7=r := by rw [pow_succ,k,one_mul]
  unfold sextic
  ring_nf
  simp only [m,k,j,i,g,f]
  ring

theorem conjugate (r x : K) (h : r^2-r+1=0) :
    (2*x-1-r*(x+1))*(x-(1-r))=(1-r)*(x-r)*(2*x-1-(1-r)*(x+1)) := by
  linear_combination ((x+1)*(x-r-1)+2-x)*h

theorem pole (t : K) : sextic t (-1)= -27 := by unfold sextic;ring

theorem move (x y t : K) (e : (x+1)*y=2*x-1) :
    (x+1)^6*sextic t y= -27*sextic t x := by
  unfold sextic
  rw [show (x+1)^6*(y^6-6*t*y^5+15*(t-1)*y^4+20*y^3-15*t*y^2+6*(t-1)*y+1)=
    ((x+1)*y)^6-6*t*(x+1)*((x+1)*y)^5+15*(t-1)*(x+1)^2*((x+1)*y)^4+
    20*(x+1)^3*((x+1)*y)^3-15*t*(x+1)^4*((x+1)*y)^2+
    6*(t-1)*(x+1)^5*((x+1)*y)+(x+1)^6 by ring,e]
  ring

def lin (x y : K) : Fin 6 → K :=
  ![y-x,(x+1)*y-(2*x-1),x*y-(x-1),(2*x-1)*y-(x-2),(x-1)*y+1,(2-x)*y-(x+1)]

theorem split (x y t : K) :
    den x*sextic t y-den y*sextic t x=3*∏ i : Fin 6, lin x y i := by
  simp [lin,Fin.prod_univ_succ,den,sextic];ring

theorem frob {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (t x : F) (fix : t^p=t) (root : sextic t x=0) (three : (3:F)≠0) :
    ∃ i : Fin 6, lin x (x^p) i=0 := by
  have a := congrArg (frobenius F p) root
  simp only [sextic,map_add,map_sub,map_mul,map_ofNat,map_one,map_pow,map_zero] at a
  change frobenius F p t=t at fix
  rw [fix] at a
  have b := split x (x^p) t
  rw [root,show sextic t (x^p)=0 from a,mul_zero,mul_zero,sub_self] at b
  obtain ⟨i,_,h⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp b.symm).resolve_left three)
  exact ⟨i,h⟩

end BitRace.Hex

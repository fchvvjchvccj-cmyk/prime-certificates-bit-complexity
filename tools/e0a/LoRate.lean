import EcExact
namespace BitRace.Low

/-- 局部下界推出低重数支撑，所有量均取自然对数。 -/
theorem rate (n r : ℝ) (hr : 0 ≤ r)
    (h : ((0.10009:ℝ)-1/12)*n < 2*0.8454+(0.10009+1/6)*r) :
    0.0628*n - 6.34 < r := by
  linarith

theorem present (n r : ℝ) (big : 146*0.69314 ≤ n)
    (h : ((0.10009:ℝ)-1/12)*n < 2*0.8454+(0.10009+1/6)*r) :
    0 < r := by
  linarith

/-- 一次或二次出现的一侧只扣一次裸素数。 -/
theorem doubleLoss (g : ℝ) (h : (0.30977+0.15530)/4-1/12 ≤ g) :
    2*0.10009 - g ≤ 0.10009+1/6 := by linarith

theorem lift {R : Type*} [CommRing R] (h : R) :
    h^12-1=(h^4-h^2+1)*(h^6-1)*(h^2+1) := by ring

theorem descent {R : Type*} [CommRing R] (a x y k : R)
    (h : x+y=a*k) (j : x*y=a^2-k) :
    x^2+a^2=k*(1+a*x) := by
  linear_combination x*h-j

theorem jump {R : Type*} [CommRing R] (a x k : R)
    (h : x^2+a^2=k*(1+a*x)) :
    (k*x-a)^2+x^2=k*(1+(k*x-a)*x) ∧ a*(k*x-a)=x^2-k := by
  constructor
  · linear_combination h
  · linear_combination -h

theorem fifth {R : Type*} [CommRing R] (z : R) :
    z^4-3*z^2+1=(z^2-1-z)*(z^2-1+z) := by ring

theorem band (t u : ℝ) (ht : t ≤ u) (hu : u ≤ 1/2) :
    t*(1-t) ≤ u*(1-u) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0≤1-u-t by linarith)]

/-- 以更细的平移格换取可变倍数的模数损失。 -/
theorem trade {g j a X D h l : ℝ} (p : 4≤D) (q : 0<g)
    (round : (g*h-D*j)^2 ≤ g^2/4)
    (s : a+l≥g/4-3) (r : X ≤ j-a-l-9) (t : j≤g/2)
    (d : g^2≤D*(g+(g/2-j)^2)) :
    D*X*(D-1)+g*h*(h+1)+2*D^2 < 2*D*h*j :=
  BitRace.Ec.degLoss p q round s (by linarith) t d

end BitRace.Low

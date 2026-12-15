import EcLift

namespace BitRace.Ec

theorem sym {R : Type*} [CommRing R] (x y w : R) (hw : w^2+w+1=0)
    (hp : y^2=x^3+1) : (x+1)*(x+w)*(x+w^2)=y^2 := by
  rw [hp]
  linear_combination (x+1)*(x+w-1)*hw

theorem descent {R : Type*} [CommRing R] (y s : R) (h : s^2= -3) :
    s*y*(y^2-9)-9*(y^2-1)=s*(y+s)^3 := by
  linear_combination (-3*y^2-3*s*y-s^2+3)*h

theorem third {a k : ℕ} (h : a=3*k+1) : (9*16^a)%7=4 := by
  rw [h,pow_succ,pow_mul]
  change (9*(4096^k*16))%7=4
  rw [Nat.mul_mod,Nat.mul_mod (4096^k),Nat.pow_mod]
  norm_num

theorem first {a k : ℕ} (h : a=3*k) : (9*16^a)%13=9 := by
  rw [h,pow_mul,Nat.mul_mod,Nat.pow_mod]
  norm_num

theorem second {a k : ℕ} (h : a=3*k+2) : (9*16^a)%13=3 := by
  rw [h,pow_add,pow_mul,Nat.mul_mod,Nat.mul_mod ((16^3)^k),Nat.pow_mod]
  norm_num

theorem extra (z : ℤ) : z^2-z+1=(z+2)*(z-3)+7 := by ring

theorem power {u v L : ℕ} (h : v^2≤1728*u^6*L^2) :
    (3*(u*v)^2) ≤ (8*(9*u^4)*L)^2 := by
  calc
    _ = (3*u^2)*v^2 := by ring
    _ ≤ (3*u^2)*(1728*u^6*L^2) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem dual {R : Type*} [CommRing R] (w x : R) (h : w^2+w+1=0) :
    -w^2*(1+x*w^2)=1-w*(x-1) := by
  linear_combination (-1-x*(w^2-w))*h

end BitRace.Ec

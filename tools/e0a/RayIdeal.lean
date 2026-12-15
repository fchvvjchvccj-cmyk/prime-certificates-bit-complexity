import RayGate
/-! 整除恒等式、双根消元和小坐标乘法。 -/
namespace BitRace.Ray
variable {R : Type*} [CommRing R]

def poly (_j r l u : R) := u^2+r*u-l
def tag (j u : R) := 1+j*u
def modulus (j r l : R) := j^2*l+r*j-1

theorem identity (j r l u : R) :
    j^2*poly j r l u=(tag j u)^2+(r*j-2)*tag j u-modulus j r l := by
  unfold poly tag modulus;ring

theorem backward (j r l u : R) :
    poly j r l u=tag j u*((1-j*u)*poly j r l u+u^2*(tag j u+r*j-2))-
      u^2*modulus j r l := by
  unfold tag poly modulus;ring

theorem both (j r l k u v : R) (a : u+v= -r-k*j) (b : u*v=k-l) :
    tag j u*tag j v= -modulus j r l ∧ poly j r l u= -k*tag j u := by
  unfold tag modulus poly
  constructor
  · linear_combination j*a+j^2*b
  · linear_combination u*a-b

theorem layer (u v z : R) (i : ℕ) (a : u=z*v) (j : ℕ) :
    u^i*v^j=z^i*v^(i+j) := by rw [a,mul_pow,pow_add,mul_assoc]

theorem fold (a b i h : R) (e : i^2= -1) (f : h^2=1+i*h) :
    (a+b*h)^2=(a+i*b)*(a-i*b)+b*(2*a+i*b)*h := by
  linear_combination b^2*(e+f)

theorem short (a b z : R) (e : z^2=z-1) :
    (a+b*z)^2=(a-b)*(a+b)+b*(2*a+b)*z := by linear_combination b^2*e

theorem cutoff (d k s : ℕ) (h : k<s) (a : 2^s ∣ d) : 2^k%d=2^k := by
  by_cases e : d=0
  · simp [e]
  exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by decide : 1<2) h).trans_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero e) a))
end BitRace.Ray

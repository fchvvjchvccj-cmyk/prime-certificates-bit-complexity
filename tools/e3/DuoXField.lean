import tools.e3.DuoXOrder
namespace BitRace.DualGate
open LatticeEnd
variable {E : Type} [Field E]

theorem orbit (r t : E) (e : (r-1)*t=r+1) :
    (t-1)*r=t+1 ∧ (r^2-1)*(t^2-1)=4*r*t := by
  constructor
  · linear_combination e
  · linear_combination (r*t+r+t-1)*e

theorem paired (r r' t t' : E) (e : (r-1)*t=r+1) (f : (r'-1)*t'=r'+1)
    (u : r*r'= -1) (h : (r-1)*(r'-1)≠0) :
    t*t'= -1 ∧ (r+r')*(t+t')=4 := by
  constructor
  · apply mul_left_cancel₀ h
    linear_combination (r'-1)*t'*e+(r+1)*f+2*u
  · apply mul_left_cancel₀ h
    linear_combination (r+r')*(r'-1)*e+(r+r')*(r-1)*f+(2*(r+r')-4)*u

theorem project (D w r t z S v : E)
    (a : r+t=w) (b : r*t= -1) (c : (r-t)^2=D*z^2)
    (e : v*z=S) : w^2+4=D*z^2 ∧ r^2+t^2=w^2+2 ∧ (w^2+4)*v^2=D*S^2 := by
  have k : w^2+4=D*z^2 := by rw [← a];linear_combination c+4*b
  refine ⟨k,?_,?_⟩
  · rw [← a]; linear_combination -2*b
  · rw [k,← e];ring

theorem avoid (r t : E) (b : r*t= -1) (h : (r^2)^2≠1) : r≠t := by
  rintro rfl
  rw [← pow_two] at b
  apply h
  rw [b];ring

variable {n F H p : ℕ}
theorem fromSigns [Fact p.Prime] [CharP E p] (d : Data n F H)
    (dv : p ∣ n) (odd : Odd p) (D : ℤ) (neg : jacobiSym D p= -1)
    (w g v : E) (hw : w^p=w) (hd : (D:E)^p=D)
    (sq : (D:E)-4=w^2) (root : g*((D:E)-g)=D)
    (hv : v^(p-1)=1)
    (a : Exact ((D:E)*v^2) (2^val (n-1)*F))
    (b : Exact (g-1) (2^val (n+1)*H)) : Hit n F H p := by
  have hp := Fact.out (p:=p.Prime)
  have m := hp.two_le
  have gp : 3 ≤ p := by have := Nat.odd_iff.mp odd;omega
  have l := Twin.selected_power (F:=E) D neg
  have nz : (D:E)≠0 := by
    intro z
    rw [z,zero_pow (by omega : p/2≠0)] at l
    exact neg_ne_zero.mpr one_ne_zero l.symm
  have t := Twin.conjugate gp w D g root hw hd sq l
  have v2 := (Twin.powers gp odd t root nz l).2.2.2.2
  have ne : (-1:E)≠1 := by
    intro e
    have q : p ∣ 2 := (CharP.cast_eq_zero_iff E p 2).mp (by push_cast;linear_combination -e)
    have := Nat.le_of_dvd (by decide : 0 < 2) q
    omega
  rw [show p/2=(p-1)/2 by have := Nat.odd_iff.mp odd;omega] at l
  exact derive d hp dv odd ne D v (g-1) hv l v2 a b

theorem viaJacobi (d : Data n F H) (D : ℤ) (neg : jacobiSym D n= -1)
    (e : ∀ p : ℕ, p.Prime → p ∣ n → jacobiSym D p= -1 → Hit n F H p)
    {s b h J : ℕ} (small : n < 2^b) (hh : 0<h) (cover : b ≤ J*h)
    (pack : ∀ j < J, j*h < b → Packet n (modulus n F H) s b h j 1) : n.Prime := by
  obtain ⟨p,hp,dv,f⟩ := Twin.choose_prime D n (by have := d.big;omega) neg
  exact finish d (e p hp dv f) small hh cover pack

end BitRace.DualGate

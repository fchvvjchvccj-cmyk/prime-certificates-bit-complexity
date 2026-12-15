import RayGate
namespace BitRace.Shift
variable {R : Type*} [CommRing R]

theorem branch (z y : R) :
    z*y^2-(z^2-1)*y-z=(y-z)*(z*y+1) := by ring

theorem expand (z u a b c e : R) :
    z*(z+u)^2+(z*a-(z^2-1)*c)*(z+u)-z*b-(z^2-1)*e=
    (1+z^2)*u+z*u^2+(z*a-(z^2-1)*(c-1))*u+
    ((z*a-(z^2-1)*(c-1))*z-z*(b-1)-(z^2-1)*e) := by ring

theorem doubleShift (z : Rˣ) (s : ℤ → R) (init : s 0=0) (one : s 1=1)
    (step : ∀ n, s (n+1)=((z:R)-↑(z⁻¹))*s n+s (n-1)) (j : ℤ) :
    (1+(z:R)^2)*s j=↑(z^(j+1))-↑((-1:Rˣ)^j)*↑(z^(1-j)) := by
  let f (i : ℤ) : R := ↑(z^(i+1))-↑((-1:Rˣ)^i)*↑(z^(1-i))
  have recu (i : ℤ) : f (i+1)=((z:R)-↑(z⁻¹))*f i+f (i-1) := by
    unfold f
    rw [show 1-(i+1)=1-i+(-1) by omega,show 1-(i-1)=1-i+1 by omega,
        show i-1+1=i by omega,show i-1=i+(-1) by omega]
    simp only [zpow_add,zpow_one,zpow_neg_one,Units.val_mul,Units.val_neg,Units.val_one,
      inv_neg,inv_one]
    have a : (z:R)*↑(z⁻¹)=1 := Units.mul_inv z
    linear_combination (↑(z^i):R)*a
  suffices p : ∀ i, (1+(z:R)^2)*s i=f i ∧ (1+(z:R)^2)*s (i+1)=f (i+1) from (p j).1
  intro i
  induction i using Int.induction_on with
  | zero => simp [init,one,f];ring
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [step,recu,add_sub_cancel_right]
    linear_combination ((z:R)-↑(z⁻¹))*ih.2+ih.1
  | pred n ih =>
    rw [sub_add_cancel]
    refine ⟨?_,ih.1⟩
    have t := ih.2
    rw [step,recu] at t
    linear_combination t-((z:R)-↑(z⁻¹))*ih.1

theorem highRow {r i d T : ℕ} (u : T≤2*d+130) (v : r+2*i≤T) (h : d < i) :
    r≤128 := by omega

theorem cubic {w : R} (eq : w^2+w+1=0) : (1-w^2)^8=81*w^2 := by
  have h : (1-w^2)^2= -3*w^2 := by linear_combination (w^2-w+1)*eq
  have t : w^3=1 := by linear_combination (w-1)*eq
  rw [show 8=2*4 by decide,pow_mul,h,mul_pow,←pow_mul,show 2*4=3*2+2 by decide,pow_add,pow_mul,t]
  ring

theorem octic (t z : R) (h : z^4= -1) :
    (1+3*t*z+3*t^2*z^2)*(1-3*t*z+3*t^2*z^2)=1-(3*t^2)^2-z^2*(3*t^2) ∧
    (1-(3*t^2)^2-z^2*(3*t^2))*(1-(3*t^2)^2+z^2*(3*t^2))=
      (3*t^2)^4-(3*t^2)^2+1 := by
  constructor
  · linear_combination 9*t^4*h
  · linear_combination -9*t^4*h

theorem embedding {t h : R} (e : h^4+1=h^2) (b : h=3*t^2) :
    (Ray.root t h^3)^2+3*t*Ray.root t h^3+3*t^2=0 := by
  rw [←pow_mul,show 3*2=2*3 by decide,pow_mul,Ray.square e b,(Ray.sparse e b).1]
  linear_combination h^2*b

theorem convolution (D b u v : R) (r i : ℕ) (lo : 1 ≤ i) (hi : i < r) :
    D^(2*i-1)*b*u*D^(2*(r-i)-1)=D^(2*r-2)*b*u ∧
    D^(2*i-1)*D^(2*(r-i)-1)*u*v=D^(2*r-2)*u*v := by
  have h : D^(2*i-1)*D^(2*(r-i)-1)=D^(2*r-2) := by
    rw [←pow_add,show 2*i-1+(2*(r-i)-1)=2*r-2 by omega]
  rw [h]
  constructor
  · linear_combination b*u*h
  · rfl

end BitRace.Shift

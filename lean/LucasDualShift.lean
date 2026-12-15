import LucasDualRange

/-! 逐项移位、辅助环同时扭转、负方向折回及两个显式逆。 -/
namespace LucasDual
variable {K : Type} [CommRing K]

theorem weight {i j r d : ℕ} (hr : 0<r) (hd : d=(j+r-1)/r) :
    let u := fun i => (i*j+r-1)/r
    let e := (6:ℕ)^(u i + d - u (i+1))
    e=1 ∨ e=6 := by
  dsimp only
  have h := LucasSplit.ceiling (i*j) j r hr
  dsimp only at h
  rw [add_mul,one_mul]
  rcases show (i*j+r-1)/r+d-(i*j+j+r-1)/r=0 ∨
      (i*j+r-1)/r+d-(i*j+j+r-1)/r=1 by omega with a|a <;> simp [a]

theorem weighted {b k t w v : K} (h : b=t*k) (e : v=k*w) :
    t*v=b*w := by rw [h,e,mul_assoc]

theorem basis {p r : ℕ} {B W : K} (e : p=4*r) (f : W^p+W^(p/2)=1)
    (endWeight : B=W*W^(p-1)) (hr : 0<r) :
    B=1-W^(2*r) := by
  rw [endWeight,←pow_succ',Nat.sub_add_cancel (by omega : 1≤p)]
  rw [show p/2=2*r by omega] at f
  linear_combination f

theorem linear {ι : Type} (s : Finset ι) (x w t v : ι → K) (b : K)
    (e : ∀ i ∈ s, t i*v i=b*w i) :
    ∑ i ∈ s, x i*(t i*v i)=b*∑ i ∈ s, x i*w i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [e i hi]
  ring

theorem periodic {a : K} {h r u i j k l : ℕ}
    (unit : a^l=1) (inv : h*r=1+l*u) (eq : i+j=k+r) :
    a^(h*i)*a^(h*j)=a^(h*k)*a := by
  rw [←pow_add,←mul_add,eq,mul_add,inv,pow_add,pow_add,pow_mul a l,unit,one_pow,pow_one,mul_one]

theorem twist (x : K) (d : ℕ) (h : x^d=1 ∨ x^d= -1) : x^(2*d)=1 := by
  rw [mul_comm,pow_mul]
  rcases h with h|h <;> rw [h] <;> ring

def inverse (x : K) (p : ℕ) :=
  (∑ i ∈ Finset.range p, x^i)+(∑ i ∈ Finset.range (p/2), x^i)

theorem minus (x : K) (p : ℕ) (f : x^p+x^(p/2)=1) :
    (1-x)*inverse x p=1 := by
  unfold inverse
  have a := geom_sum_mul x p
  have b := geom_sum_mul x (p/2)
  linear_combination -a-b-f

theorem plus (x : K) {r : ℕ} (f : x^(4*r)+x^(2*r)=1) :
    (1+x)*inverse (-x) (4*r)=1 := by
  rw [←sub_neg_eq_add]
  apply minus
  rw [show 4*r/2=2*r by omega,show 4*r=2*(2*r) by omega,pow_mul (-x),neg_sq,←pow_mul,
    show 2*(2*r)=4*r by omega,pow_mul (-x) 2 r,neg_sq,←pow_mul]
  exact f

theorem twistedInverse (x g : K) {r : ℕ}
    (f : x^(4*r)+g^2*x^(2*r)=g^4) :
    (1-x)*((∑ i ∈ Finset.range (4*r), x^i)+g^2*(∑ i ∈ Finset.range (2*r), x^i)) =
      1+g^2-g^4 := by
  have a := geom_sum_mul x (4*r)
  have b := geom_sum_mul x (2*r)
  linear_combination -a-g^2*b-f

end LucasDual

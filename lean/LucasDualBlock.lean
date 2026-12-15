import LucasDualChain

/-! 组内直接折回的恒等式与辅助特征五退化。 -/
namespace LucasDual
variable {A : Type} [CommRing A]

def acc (a b u v t : A) := a*b*t+a*v+b*u

theorem tail (a b u v t : A) :
    (a*t+u)*(b*t+v)=t*acc a b u v t+u*v := by
  unfold acc
  ring

theorem triangle (a b x y d e t k : A) :
    acc (k*a+d) (k*b+e) x y t =
      k*acc a b (d*t+x) (e*t+y) (k*t)+d*e*t+d*y+e*x := by
  unfold acc
  ring

theorem squareTail (a u t : A) :
    (a*t+u)^2=t*(a^2*t+2*a*u)+u^2 := by ring

theorem singular (x : ZMod 5) (r : ℕ) :
    x^(4*r)+x^(2*r)-1=(x^(2*r)+3)^2 := by
  rw [show 4*r=2*r*2 by omega,pow_mul]
  generalize x^(2*r)=y
  revert y
  decide

theorem cross (B v w h : ℤ)
    (e : v=2*w+2*(B+1)*h) :
    B-1 ∣ v/2-w-2*h := by
  have t : v/2=w+(B+1)*h := by
    rw [e,show 2*w+2*(B+1)*h = 2*(w+(B+1)*h) by ring]
    omega
  exact ⟨h,by rw [t]; ring⟩

theorem evenLift (B a h s : ℤ) (r : ℤ)
    (d : 2 ∣ a+h+r*(B-s)) :
    B-s ∣ a+h-2*((a+h+r*(B-s))/2) := by
  have e : 2*((a+h+r*(B-s))/2)=a+h+r*(B-s) := by omega
  refine ⟨-r,?_⟩
  linear_combination -e

end LucasDual

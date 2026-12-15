import StarSingle

/-! 旧八次族在正方向下直接乘三次幂，可比四次幂的余式多排除一段。 -/
namespace BitRace.Star

def rest (A w u : ℤ) :=
  A*(w^2+w+1)+(2-4*A*w)-u*((8*A-6)*w-8*A-4)+u^2*(12*w+8*A-4)+u^3

theorem cubic {A w u N : ℤ}
    (eq : N=2*(w^2-3)*(w^4+w^2+1)-1+A*(w^4+w^2+1)*(w^4-3*w^2+1))
    (dv : u*(w^2+w+1)+1 ∣ N) : u*(w^2+w+1)+1 ∣ rest A w u := by
  let h := w^2+w+1
  let c := 2-4*A*w
  let d := (8*A-6)*w-8*A-4
  let r := 12*w+8*A-4
  let j := (A*h+c)*((u*h)^2-u*h+1)+d*u*(u*h-1)+r*u^2
  obtain ⟨b,hb⟩ := dv
  refine ⟨j-u^3*b,?_⟩
  unfold j h c d r rest
  linear_combination u^3*eq-u^3*hb

theorem restNe {A w u : ℤ} (ha : A=6 ∨ A=20)
    (w5 : w%5=1 ∨ w%5=4) (w3 : w%3=0) : rest A w u ≠ 0 := by
  intro z
  unfold rest at z
  rcases ha with rfl|rfl
  · have h := congrArg (fun t : ℤ => (t:ZMod 5)) z
    push_cast at h
    have e : w=5*(w/5)+w%5 := by omega
    have m : (w:ZMod 5)=1 ∨ (w:ZMod 5)=4 := by
      conv => lhs;lhs;rw [e]
      conv => rhs;lhs;rw [e]
      rcases w5 with i|i <;> rw [i] <;> push_cast <;>
        rw [show (5:ZMod 5)=0 by decide,zero_mul,zero_add] <;> simp
    generalize (u:ZMod 5)=v at h
    revert h
    generalize (w:ZMod 5)=x at *
    revert m x v
    decide
  · have h := congrArg (fun t : ℤ => (t:ZMod 3)) z
    push_cast at h
    have m : (w:ZMod 3)=0 := by
      have e : w=3*(w/3) := by omega
      rw [e];push_cast;rw [show (3:ZMod 3)=0 by decide,zero_mul]
    rw [m] at h
    generalize (u:ZMod 3)=v at h
    revert h v
    decide

theorem cut {A w u N : ℤ}
    (ha : A=6 ∨ A=20) (w5 : w%5=1 ∨ w%5=4) (w3 : w%3=0)
    (eq : N=2*(w^2-3)*(w^4+w^2+1)-1+A*(w^4+w^2+1)*(w^4-3*w^2+1))
    (lt : |rest A w u| < |u*(w^2+w+1)+1|) :
    ¬u*(w^2+w+1)+1 ∣ N := by
  intro d
  obtain ⟨k,hk⟩ := cubic eq d
  have e : |u*(w^2+w+1)+1| ∣ |rest A w u| := ⟨|k|, by rw [hk,abs_mul]⟩
  exact (not_le.mpr lt) (Int.le_of_dvd (abs_pos.mpr (restNe ha w5 w3)) e)

end BitRace.Star

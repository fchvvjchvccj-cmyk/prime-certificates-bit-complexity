import StarRound

/-! 取整后三种八次多项式的同余矛盾。 -/
namespace BitRace.Star

theorem mod8 {a b c : ℤ} (ea : a%2=0) (eb : b%2=0) (ec : c%2=0) :
    a*b*c%8=0 := by
  have x : a=2*(a/2) := by omega
  have y : b=2*(b/2) := by omega
  have z : c=2*(c/2) := by omega
  have m : a*b*c=8*((a/2)*(b/2)*(c/2)) := by
    linear_combination b*c*x+2*(a/2)*c*y+4*(a/2)*(b/2)*z
  rw [m];simp

theorem sixLocal {x a u : ℤ} (net : x%3≠0) (ak : a%3≠0)
    (unit : u=1 ∨ u= -1) (side : (x-a*u)%3≠0) : x%3=(-a*u)%3 := by
  rcases unit with rfl|rfl <;> simp only [mul_one,mul_neg,neg_neg] at * <;> omega

theorem six {a b c x y z u v w F : ℤ}
    (h : a*b*c=F) (ev : a*b*c%8=0)
    (i : u=1 ∨ u= -1) (j : v=1 ∨ v= -1) (k : w=1 ∨ w= -1)
    (f8 : F%8=(2-6*(u+v+w))%8) (f3 : F%3=2)
    (n : x*y*z%3=2)
    (a1 : (x-a*u)%3≠0) (a2 : (y-b*v)%3≠0) (a3 : (z-c*w)%3≠0) : False := by
  have t : u*v*w=1 := by
    rcases i with rfl|rfl <;> rcases j with rfl|rfl <;> rcases k with rfl|rfl <;>
      norm_num at * <;> omega
  have nz {r s l : ℤ} (e : r*s*l%3=2) : r%3≠0 ∧ s%3≠0 ∧ l%3≠0 := by
    rw [Int.mul_emod,Int.mul_emod r] at e
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩ <;> simp [h] at e
  obtain ⟨na,nb,nc⟩ := nz (show a*b*c%3=2 by rw [h,f3])
  obtain ⟨nx,ny,nz'⟩ := nz n
  have comp : x*y*z%3=((-a*u)*(-b*v)*(-c*w))%3 := by
    rw [Int.mul_emod,Int.mul_emod x,sixLocal nx na i a1,sixLocal ny nb j a2,
      sixLocal nz' nc k a3,Int.mul_emod ((-a*u)*(-b*v)),Int.mul_emod (-a*u)]
  have e : (-a*u)*(-b*v)*(-c*w)= -(a*b*c)*(u*v*w) := by ring
  rw [e,t,h,mul_one] at comp
  omega

theorem other {a b c F : ℤ} (h : a*b*c=F) (ev : a*b*c%8=0)
    (par : F%4=2 ∨ F%2=1) : False := by omega

end BitRace.Star

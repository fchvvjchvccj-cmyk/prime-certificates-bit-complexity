import TriCarry

/-! 用整数计算进位，正负两个符号同时适用。 -/
namespace BitRace.Tri

theorem oriented {H L R c a b N : ℤ} (big : 10000≤H)
    (lo : 1≤c) (hi : c≤9) (odd : c%2=1) (lm : L%4=2)
    (l1 : 100*|L-2*H|≤H) (r1 : 100*|R|≤H)
    (ap : 2≤a) (bp : 2≤b) (ea : a%2=0) (eb : b%2=0)
    (form : N+c=H*(H*L+R))
    (prod : N=(a*H+1)*(b*H-c) ∨ N=(a*H-1)*(b*H+c)) : False := by
  have m : a*b%4=0 := by
    have ha : a=2*(a/2) := by omega
    have hb : b=2*(b/2) := by omega
    rw [show a*b=4*((a/2)*(b/2)) by
      linear_combination b*ha+2*(a/2)*hb]
    simp
  apply carry (k:=L-a*b) big lo hi odd l1 r1 ap bp ea eb (by omega) (by ring)
  rcases prod with z|z
  · left
    apply mul_left_cancel₀ (show H≠0 by omega)
    linear_combination form-z
  · right
    apply mul_left_cancel₀ (show H≠0 by omega)
    linear_combination z-form

theorem shape (s i j : ℤ) (h : i^2=1) (e : j^2=1) :
    2*s^6-4*s^4-4*s^2-7+(5-4*j)=
      (s^2+i*s+j)*((s^2+i*s+j)*(2*s^2-4*i*s+2-4*j)+j*(12*i*s-4)) := by
  have u : i=1 ∨ i= -1 := by
    have t : (i-1)*(i+1)=0 := by linear_combination h
    rcases mul_eq_zero.mp t with z|z <;> omega
  have v : j=1 ∨ j= -1 := by
    have t : (j-1)*(j+1)=0 := by linear_combination e
    rcases mul_eq_zero.mp t with z|z <;> omega
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> ring

theorem window {s i j : ℤ} (big : 10000 ≤ s) (ev : s%2=0)
    (h : i^2=1) (e : j^2=1) :
    let H := s^2+i*s+j
    let L := 2*s^2-4*i*s+2-4*j
    let R := j*(12*i*s-4)
    10000≤H ∧ L%4=2 ∧ 100*|L-2*H|≤H ∧ 100*|R|≤H := by
  have pi : |i|=1 := by nlinarith [sq_abs i,abs_nonneg i]
  have pj : |j|=1 := by nlinarith [sq_abs j,abs_nonneg j]
  have r : |i*s|=s := by rw [abs_mul,pi,one_mul,abs_of_pos (by omega)]
  have b := abs_le.mp r.le
  have c := abs_le.mp pj.le
  have ss : 10000*s ≤ s^2 := by nlinarith
  have div : s^2=2*(s/2*s) := by
    rw [←mul_assoc,show 2*(s/2)=s by omega,sq]
  dsimp only
  refine ⟨by omega,by rw [show 4*i*s=4*(i*s) by ring];omega,?_,?_⟩
  · rw [show 4*i*s=4*(i*s) by ring,←abs_of_pos (by decide : (0:ℤ)<100),←abs_mul,abs_le]
    constructor <;> linarith
  · rw [abs_mul,pj,one_mul,←abs_of_pos (by decide : (0:ℤ)<100),←abs_mul,abs_le]
    constructor <;> linarith

end BitRace.Tri

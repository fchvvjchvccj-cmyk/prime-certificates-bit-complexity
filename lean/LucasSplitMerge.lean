import LucasSplitGate

/-! 两字段合并。二次关系的递推不选平方根，也不约掉零因子。 -/
namespace LucasSplit
open BitRace.Hidden LucasSpan LucasBlend
variable {L : Type} [CommRing L] {x y w s : L} {i k a c : ℕ}

def rel (x y w : L) := w^2-x*y*w+x^2+y^2-4

theorem twoD (x : L) : D x 2=x^2-2 := by simp [D,pow_two]
theorem threeD (x : L) : D x 3=x^3-3*x := by simp only [D];ring

theorem squareRel (x y w : L) : rel (D x 2) (D y 2) (D w 2) =
    rel x y w * (w^2+x*y*w+x^2+y^2-4) := by
  rw [twoD,twoD,twoD]
  unfold rel
  ring

theorem iterateRel (e : rel x y w=0) (i : ℕ) :
    rel (D x (2^i)) (D y (2^i)) (D w (2^i))=0 := by
  induction i with
  | zero => simpa [D] using e
  | succ i ih => rw [pow_succ,←compose,←compose,←compose,squareRel,ih,zero_mul]

theorem flip (e : rel 1 y w=0) (k : ℕ) :
    D w (3^(k+1))= -D y (3^(k+1)) := by
  induction k with
  | zero =>
    rw [pow_one,threeD,threeD]
    unfold rel at e
    linear_combination (w+y)*e
  | succ k ih =>
    rw [pow_succ _ (k+1),←compose,←compose,ih,threeD,threeD]
    ring

theorem terminal (i : ℕ) : D (1:L) (2^(i+1))= -1 := by
  induction i with
  | zero => rw [pow_one,twoD];ring
  | succ i ih => rw [pow_succ _ (i+1),←compose,ih,twoD];ring

theorem anyRoot (u : D x (2^(i+1))=1) (v : D y (3^(k+1))=1)
    (e : rel x y w=0) : D w (2^(i+1)*3^(k+1))=1 := by
  have r := iterateRel e (i+1)
  rw [u] at r
  rw [←compose,flip r k,compose,mul_comm,←compose,v,terminal,neg_neg]

theorem discriminant (u : D x a=1) : (x^2-4)*F x a^2= -3 := by
  have h := disc x a
  rw [u] at h
  linear_combination -h

theorem rootSquare (three : IsUnit (3:L)) (u : D x a=1) (v : D y c=1)
    (hs : 3*s= -(x^2-4)*(y^2-4)*F x a*F y c) :
    s^2=(x^2-4)*(y^2-4) := by
  apply (three.pow 2).mul_left_cancel
  rw [←mul_pow,hs]
  calc
    _ = (x^2-4)*(y^2-4)*((x^2-4)*F x a^2)*((y^2-4)*F y c^2) := by ring
    _ = _ := by rw [discriminant u,discriminant v];ring

theorem relation (two : IsUnit (2:L)) (r : s^2=(x^2-4)*(y^2-4))
    (e : 2*w=x*y+s) : rel x y w=0 := by
  apply (two.pow 2).mul_left_cancel
  unfold rel
  linear_combination (2*w-x*y+s)*e+r

theorem merge (two : IsUnit (2:L)) (three : IsUnit (3:L))
    (u : D x (2^(i+1))=1) (v : D y (3^(k+1))=1)
    (hs : 3*s= -(x^2-4)*(y^2-4)*F x (2^(i+1))*F y (3^(k+1)))
    (hw : 2*w=x*y+s ∨ 2*w=x*y-s) : D w (2^(i+1)*3^(k+1))=1 := by
  have b := rootSquare three u v hs
  apply anyRoot u v
  rcases hw with hw|hw
  · exact relation two b hw
  · apply relation two (s:=-s)
    · rw [neg_sq,b]
    · rwa [←sub_eq_add_neg]

theorem solve {z : L} (h : IsUnit z) (t : L) : ∃ s, z*s=t := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨↑u⁻¹*t,by rw [←mul_assoc,Units.mul_inv,one_mul]⟩

theorem branches (two : IsUnit (2:L)) (three : IsUnit (3:L))
    (u : D x (2^(i+1))=1) (v : D y (3^(k+1))=1) :
    ∃ s p m : L, 3*s= -(x^2-4)*(y^2-4)*F x (2^(i+1))*F y (3^(k+1)) ∧
      2*p=x*y+s ∧ 2*m=x*y-s ∧ D p (2^(i+1)*3^(k+1))=1 ∧
      D m (2^(i+1)*3^(k+1))=1 := by
  obtain ⟨s,hs⟩ := solve three
    (-(x^2-4)*(y^2-4)*F x (2^(i+1))*F y (3^(k+1)))
  obtain ⟨p,hp⟩ := solve two (x*y+s)
  obtain ⟨m,hm⟩ := solve two (x*y-s)
  exact ⟨s,p,m,hs,hp,hm,merge two three u v hs (.inl hp),merge two three u v hs (.inr hm)⟩

end LucasSplit

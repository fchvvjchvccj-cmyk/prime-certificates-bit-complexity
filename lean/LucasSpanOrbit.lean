import LucasSpanFamily

/-! 固定起点长链的真实返回。先验阶门给周期，直接检验两个状态也足够。 -/
namespace LucasSpan
open BitRace.Hidden LucasBlend
variable {A : Type} [CommRing A] {z w x : A} {k j r : ℕ}

theorem sumD (m : z*w=1) (i : ℕ) : D (z+w) i=z^i+w^i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [D];ring
  | one => simp [D]
  | more i a b =>
    rw [D,a,b]
    simp only [pow_succ]
    linear_combination (z^i+w^i)*m

theorem fullOrderReturn (m : z*w=1) (h : D (z+w) k=1) : z^(6*k)=1 := by
  rw [sumD m] at h
  have u : z^k*w^k=1 := by rw [←mul_pow,m,one_pow]
  have a : (z^k)^2-z^k+1=0 := by linear_combination z^k*h-u
  have b : (z^k)^3= -1 := by linear_combination (z^k+1)*a
  rw [mul_comm,pow_mul,show 6=3*2 by decide,pow_mul,b]
  ring

theorem trueReturn (m : z*w=1) (h : D (z+w) k=1) (q : 6*k=r^2+r) :
    D (z+w) (r^2)=D (z+w) r := by
  have eq := fullOrderReturn m h
  rw [q,pow_add] at eq
  have swap (a b c : A) (l : a*b=1) (t : b*c=1) : a=c := by
    rw [←mul_one a,←t,←mul_assoc,l,one_mul]
  have e : z^r*w^r=1 := by rw [←mul_pow,m,one_pow]
  have f : z^(r^2)*w^(r^2)=1 := by rw [←mul_pow,m,one_pow]
  rw [sumD m,sumD m,swap _ _ _ eq e,
    ←swap (z^r) _ _ ((mul_comm _ _).trans eq) f,add_comm]

theorem period (a : D x (36^(2*j))=D x (36^j)) (s l : ℕ) :
    D x (36^(j+s+l*j))=D x (36^(j+s)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show j+s+(l+1)*j=2*j+(s+l*j) by ring,pow_add,←compose,a,
      compose,←pow_add,←Nat.add_assoc,ih]

end LucasSpan

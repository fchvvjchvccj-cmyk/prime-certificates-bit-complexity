import LucasSpanGate

/-! 单迹与射影零测之间的双向取值。分母只用单位性，不假设整环。 -/
namespace LucasSpan
open BitRace.Hidden LucasRay
variable {A : Type} [CommRing A] {x y : A} {k : ℕ}

def norm (y : A) := y^2-y+1

theorem coords (y : A) (k : ℕ) : test y 1 k=(pair y 1 k).1+(pair y 1 k).2 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [test,seq,pair]
  | one => simp [test,seq,pair]
  | more k a b =>
    unfold test at *
    rw [seq,b,a]
    simp only [pair]
    ring

theorem unitY (three : IsUnit (3:A)) (pos : 0<k) (ok : test y 1 k=0) :
    IsUnit (norm y) := by
  obtain ⟨d,hd⟩ := three.exists_right_inv
  have p : IsCoprime (norm y) (y+1) := by
    refine ⟨d,(2-y)*d,?_⟩
    unfold norm
    linear_combination hd
  have q : IsCoprime (norm y) (2*y-1) := by
    refine ⟨4*d,-(2*y-1)*d,?_⟩
    unfold norm
    linear_combination hd
  have r (j : ℕ) : norm y ∣ (y+1)*(2*y-1)^j-test y 1 (j+1) := by
    induction j with
    | zero => simp [test,seq]
    | succ j ih =>
      obtain ⟨t,h⟩ := ih
      refine ⟨t*(2*y-1)+test y 1 j,?_⟩
      unfold test at *
      rw [seq,pow_succ]
      unfold norm at *
      linear_combination (2*y-1)*h
  obtain ⟨j,h⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [h] at ok
  have g := r j
  rw [ok,sub_zero] at g
  exact isUnit_of_dvd_one ((p.mul_right (show IsCoprime (norm y) ((2*y-1)^j) from q.pow_right)).dvd_of_dvd_mul_right (by simpa using g))

def im (u : A × A) := 2*u.1*u.2-u.2^2

theorem scaledF (e : norm y*x=2*norm y-3) (k : ℕ) :
    norm y * im (pair y 1 k) = norm y^k*F x k*(2*y-1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [im,pair,F]
  | one => simp [im,pair,F]
  | more k a b =>
    have m := congrArg (fun t => t*(norm y^k)*F x (k+1)*(2*y-1)) e
    rw [recur x k,pow_succ,pow_succ]
    rw [pow_succ] at b
    have f : im (pair y 1 (k+2))=
        (2*norm y-3)*im (pair y 1 (k+1))-norm y^2*im (pair y 1 k) := by
      simp only [im,pair,norm];ring
    rw [f]
    linear_combination (2*norm y-3)*b - norm y^2*a - norm y*m

theorem orient (un : IsUnit (norm y)) (two : IsUnit (2:A))
    (e : norm y*x=2*norm y-3) (k : ℕ) :
    test y 1 k=0 ↔ D x k=1 ∧ (2*y-1)*F x k= -norm y := by
  let u := (pair y 1 k).1
  let v := (pair y 1 k).2
  have t : norm y^k*D x k=2*u^2-2*u*v-v^2 := by
    have l : y^2-y*1+1^2=norm y := by simp [norm]
    have h := LucasRay.scaled y 1 x (by rw [l];unfold norm at *;linear_combination e) k
    rw [l] at h
    exact h
  have m : u^2-u*v+v^2=norm y^k := by simpa [norm,N,u,v] using norms y 1 k
  have f : norm y*(2*u*v-v^2)=norm y^k*F x k*(2*y-1) := scaledF e k
  rw [coords]
  change u+v=0 ↔ _
  constructor
  · intro h
    constructor
    · apply (un.pow k).mul_left_cancel
      linear_combination t+(u-2*v)*h+m
    · apply (un.pow k).mul_left_cancel
      linear_combination -f+norm y*u*h-norm y*m
  rintro ⟨a,b⟩
  rw [a,mul_one] at t
  have h1 : (u+v)*(u-2*v)=0 := by linear_combination -t-m
  have h2 : (u+v)*u=0 := by
    apply un.mul_left_cancel
    linear_combination f+norm y^k*b+norm y*m
  have h3 : (u+v)*v=0 := by
    apply two.mul_left_cancel
    linear_combination h2-h1
  apply (un.pow k).mul_left_cancel
  linear_combination (u-v)*h2+v*h3-(u+v)*m

end LucasSpan

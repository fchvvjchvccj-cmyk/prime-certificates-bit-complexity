import LucasTwoCompress

/-! 差商直接递推，含对角线的取值。先在通用环消去因子，再特化。 -/
namespace LucasDelta
open BitRace.Hidden
variable {R S : Type*} [CommRing R] [CommRing S]

def Q (x y : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | k+2 => x*Q x y (k+1)+D y (k+1)-Q x y k

theorem diff (x y : R) (k : ℕ) : (x-y)*Q x y k=D x k-D y k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [D,Q]
  | one => simp [D,Q]
  | more j ih jh =>
    rw [Q,D,D]
    linear_combination x*jh-ih

theorem mapD (g : R →+* S) (x : R) (j : ℕ) : g (D x j)=D (g x) j := (mapTrace g x j).1
theorem mapW (g : R →+* S) (x : R) (j : ℕ) : g (W x j)=W (g x) j := (mapTrace g x j).2
theorem mapQ (g : R →+* S) (x y : R) (j : ℕ) : g (Q x y j)=Q (g x) (g y) j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [Q]
  | one => simp [Q]
  | more k ih jh => rw [Q,map_sub,map_add,map_mul,mapD,ih,jh,Q]

theorem bilinear {x u y v : R} (a : x*u=1) (b : y*v=1) :
    x*(x+u+(y+v))=(x*y+1)*(x*v+1) := by
  linear_combination a-x^2*b

theorem pair {x u y v : R} (a : x*u=1) (b : y*v=1) (k : ℕ) :
    D (x+u) (2*k+1)-D (-(y+v)) (2*k+1)=
    (x+u+(y+v))*(W (x*y+u*v) k*W (x*v+u*y) k) := by
  let l := 2*k+1
  have e : (-y)*(-v)=1 := by rw [neg_mul_neg,b]
  have h : Odd l := ⟨k,rfl⟩
  have h1 := identity (z:=x*y) (y:=x*y+u*v) (by
    rw [mul_add,←sq,mul_mul_mul_comm x y u v,a,b,one_mul]) k
  have h2 := identity (z:=x*v) (y:=x*v+u*y) (by
    rw [mul_add,←sq,mul_mul_mul_comm x v u y,a,mul_comm v y,b,one_mul]) k
  have r := bilinear (x:=x^l) (u:=u^l) (y:=y^l) (v:=v^l)
    (by rw [←mul_pow,a,one_pow]) (by rw [←mul_pow,b,one_pow])
  rw [neg_add,traceD a,traceD e,h.neg_pow,h.neg_pow,←neg_add,sub_neg_eq_add]
  have iz : IsUnit (x^l) := ⟨⟨_,u^l,by rw [←mul_pow,a,one_pow],
    by rw [mul_comm,←mul_pow,a,one_pow]⟩,rfl⟩
  apply iz.mul_left_cancel
  change x^l*(x^l+u^l+(y^l+v^l))=_
  change _=(x*y)^l+1 at h1
  change _=(x*v)^l+1 at h2
  rw [r,←mul_pow,←mul_pow,←h1,←h2]
  have f : x^l=x*((x*y)^k*(x*v)^k) := by
    rw [←mul_pow,mul_mul_mul_comm x y x v,b,mul_one,←sq,←pow_mul]
    unfold l;rw [pow_succ,mul_comm]
  rw [f]
  linear_combination -((x*y)^k*(x*v)^k*W (x*y+u*v) k*W (x*v+u*y) k)*bilinear a b

theorem product {E : Type*} [Field E] [IsAlgClosed E] [CharZero E] (t : E)
    (a b k : ℕ) (ab : b≤a) :
    (D t a+D t b)*Q (D t a) (-D t b) (2*k+1)=
      (D t a+D t b)*(W (D t (a+b)) k*W (D t (a-b)) k) := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (by decide : 0<2)
  let x := (t+c)/2
  let u := (t-c)/2
  have m : x*u=1 := by unfold x u;field_simp;linear_combination -hc
  have ha (i : ℕ) : x^i*u^i=1 := by rw [←mul_pow,m,one_pow]
  have w (i : ℕ) : D t i=x^i+u^i := by
    rw [show t=x+u by unfold x u;ring,traceD m]
  have p : D t (a-b)=x^a*u^b+u^a*x^b := by
    rw [w,show a=(a-b)+b by omega]
    simp only [Nat.add_sub_cancel,pow_add,mul_assoc,ha,show u^b*x^b=1 by rw [mul_comm,ha],mul_one]
  rw [←sub_neg_eq_add,diff,sub_neg_eq_add,p,w a,w b,w (a+b),pow_add,pow_add]
  exact pair (ha a) (ha b) k

theorem split (t : R) (a b k : ℕ) (ab : b≤a) :
    Q (D t a) (-D t b) (2*k+1)=W (D t (a+b)) k*W (D t (a-b)) k := by
  let P := Polynomial ℤ
  let f := FractionRing P
  let E := AlgebraicClosure f
  let g := (algebraMap f E).comp (algebraMap P f)
  have inj : Function.Injective g := (algebraMap f E).injective.comp (IsFractionRing.injective P f)
  let X : P := Polynomial.X
  have nz : D X a+D X b≠0 := by
    have two (i : ℕ) : D (2:ℤ) i=2 := by
      induction i using Nat.twoStepInduction with
      | zero => rfl
      | one => rfl
      | more j ih jh => rw [D,ih,jh];decide
    intro h
    have q := congrArg (Polynomial.evalRingHom (2:ℤ)) h
    rw [map_add,mapD,mapD,show (Polynomial.evalRingHom (2:ℤ)) X=2 from Polynomial.eval_X,
      two,two,map_zero] at q
    contradiction
  have e : Q (D X a) (-D X b) (2*k+1)=W (D X (a+b)) k*W (D X (a-b)) k := by
    apply mul_left_cancel₀ nz
    apply inj
    simp only [map_mul,map_add,map_neg,mapD,mapQ,mapW]
    exact product (g X) a b k ab
  have eq := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) t) e
  simp only [map_mul,map_neg,mapD,mapQ,mapW,show (Polynomial.eval₂RingHom
    (Int.castRingHom R) t) X=t from Polynomial.eval₂_X _ _] at eq
  exact eq
end LucasDelta

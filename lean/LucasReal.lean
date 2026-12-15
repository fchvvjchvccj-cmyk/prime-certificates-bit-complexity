import LucasSpanEquiv

/-! 范数一商的半指数检验与不必先求商的精确顶验。 -/
namespace LucasSpan
open BitRace.Hidden
variable {A : Type} [CommRing A] {J B U V L S T X e : A} {h n : ℕ}

def half (x J B : A) (h : ℕ) := F x (h+1)*J-F x h*B

theorem half_eq (m : U*V=1) (d : U*B=J) (h : ℕ) :
    half (U+V) J B h=J*U^h := by
  have p : V*J=B := by rw [←d,←mul_assoc,mul_comm V U,m,one_mul]
  unfold half
  rw [lucas m h,←p]
  ring

theorem frob (m : U*V=1) (d : U*B=J) (j : J*B=L) (s : S*T=L)
    (l : IsUnit L) (r : n=2*h+1) (eps : e^2=1)
    (check : half (U+V) J B h=e*S) : U^n*T=S := by
  have ju : L*U=J^2 := by rw [←j,mul_assoc,mul_comm B U,d,pow_two]
  have sq := congrArg (fun z => z^2) check
  change (half (U+V) J B h)^2=(e*S)^2 at sq
  rw [half_eq m d h,mul_pow,mul_pow,eps,one_mul,←pow_mul,←ju] at sq
  have a : L*U^n=S^2 := by
    rw [r,pow_succ,mul_comm 2 h]
    linear_combination sq
  apply l.mul_left_cancel
  rw [←mul_assoc,a,←s]
  ring

theorem full (m : U*V=1) (d : U*B=J) (j : J*B=L) (r : n=2*h+1) :
    J^n=L^h*half (U+V) J B h := by
  have ju : L*U=J^2 := by rw [←j,mul_assoc,mul_comm B U,d,pow_two]
  rw [half_eq m d h,r,pow_succ,pow_mul,←ju,mul_pow]
  ring

theorem realComplete (m : U*V=1) (d : U*B=J) (j : J*B=L) (r : n=2*h+1)
    (primeTop : J^n=S) (euler : L^h=e) (eps : e^2=1) :
    half (U+V) J B h=e*S := by
  rw [full m d j r,euler] at primeTop
  rw [←primeTop,←mul_assoc,←pow_two,eps,one_mul]

def P (x l : A) : ℕ → A
  | 0 => 0
  | 1 => 1
  | k+2 => x*P x l (k+1)-l*P x l k

theorem power (j : J*B=L) (k : ℕ) :
    J^k=P (J+B) L (k+1)-B*P (J+B) L k := by
  induction k with
  | zero => simp [P]
  | succ k a =>
    rw [pow_succ,a]
    simp only [P]
    linear_combination -P (J+B) L k*j

theorem addP (x l : A) (i j : ℕ) :
    P x l (i+j+1)=P x l (i+1)*P x l (j+1)-l*P x l i*P x l j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp only [P];ring
  | more j a b =>
    rw [←Nat.add_assoc i j 1] at b
    rw [show i+(j+2)+1=i+j+1+2 by omega,P,b,a]
    simp only [P]
    ring

theorem twice (x l : A) (i : ℕ) :
    P x l (2*i)=P x l i*(2*P x l (i+1)-x*P x l i) ∧
    P x l (2*i+1)=P x l (i+1)^2-l*P x l i^2 ∧
    P x l (2*i+2)=P x l (i+1)*(x*P x l (i+1)-2*l*P x l i) := by
  have f (k : ℕ) : P x l (2*k)=P x l k*(2*P x l (k+1)-x*P x l k) := by
    cases k with
    | zero => simp [P]
    | succ k =>
      rw [show 2*(k+1)=k+(k+1)+1 by omega,addP]
      simp only [P]
      ring
  refine ⟨f i,?_,?_⟩
  · rw [two_mul,addP];ring
  · rw [←Nat.mul_succ,f]
    simp only [P]
    ring

theorem orderLift (t : A) (j : J*B=L) (k : ℕ) (link : L*t=J^2+B^2) :
    L^k*half t J B k=J^(2*k+1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [half,F]
  | one =>
    simp only [half,F,pow_one,mul_one,sub_zero]
    linear_combination J*link+B*j
  | more k x y =>
    have recu : half t J B (k+2)=t*half t J B (k+1)-half t J B k := by
      simp only [half,F];ring
    have e : L^(k+2)*half t J B (k+2) =
        (L*t)*(L^(k+1)*half t J B (k+1))-L^2*(L^k*half t J B k) := by
      rw [recu,pow_succ,pow_succ];ring
    rw [e,x,y,link,←j,show 2*(k+1)+1=2*k+1+2 by omega,
      show 2*(k+2)+1=2*k+1+4 by omega,pow_add J (2*k+1),pow_add J (2*k+1)]
    ring

end LucasSpan

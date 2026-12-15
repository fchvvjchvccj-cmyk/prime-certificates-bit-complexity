import LucasQuartFold
namespace LucasQuart
open LucasTwoGate

def table (j : ℕ) : ℕ × ℕ :=
  match j with
  | 2 | 5 | 14 | 19 => (61,61)
  | 7 => (151,151)
  | 17 | 29 => (7,31)
  | 20 => (7,151)
  | 25 => (61,7)
  | _ => (13,13)

def entry (j : ℕ) : Bool :=
  let t := 9*4^j
  let n := t*t+t-1
  let (l,r) := table j
  if j%5=1 then decide (n%11=0 ∧ 4^5%11=1)
  else if j%5=3 then decide (n%31=0 ∧ 4^5%31=1)
  else decide (4^30%l=1 ∧ 4^30%r=1 ∧
    (n%l)^((l-1)/3)%l>1 ∧ (n%r)^((r-1)/2)%r=(if r%4=1 then r-1 else 1))

theorem tableCheck : ∀ j : Fin 30, entry j.val=true := by decide +kernel

variable {K : Type} [Field K] {x u y v : K}

theorem terminal (a : x*u=1) (b : y*v=1) (w : x*y+u*v=1) :
    conic (x+u) (y+v)=0 := by rw [factor a b,w,sub_self,zero_mul]

theorem safe (two : (2:K)≠0) (three : (3:K)≠0) (a : x*u=1)
    (hit : conic (x+u) (y+v)=0) {s : ℕ} (pw : x^(6*s+1)=1) :
    x+u+(y+v)+3≠0 := by
  intro bad
  unfold conic at hit
  have q : (x+u+1)*(x+u+2)=0 := by
    apply mul_left_cancel₀ three
    linear_combination hit+(2*(x+u)-(y+v)+3)*bad
  have h : x^6=1 := by
    rcases mul_eq_zero.mp q with e|e
    · have l : x^3=1 := by linear_combination (x-1)*(x*e-a)
      rw [show 6=3*2 by decide,pow_mul,l,one_pow]
    have l : x+1=0 := by
      apply sq_eq_zero_iff.mp
      linear_combination x*e-a
    rw [eq_neg_of_add_eq_zero_left l];norm_num
  rw [pow_succ,pow_mul,h,one_pow,one_mul] at pw
  rw [pw,one_mul] at a
  rw [pw,a,show (1:K)+1+1=3 by ring,show (1:K)+1+2=2*2 by ring] at q
  exact mul_ne_zero three (mul_ne_zero two two) q

theorem binary (a : x*u=1) (b : y*v=1) (w : x*y= -1) : x+u+(y+v)=0 := by
  have l : x+v=0 := by linear_combination v*w-x*b
  have r : y+u=0 := by linear_combination u*w-y*a
  linear_combination l+r

theorem oneWord {i n : ℕ} (sh : Shape n (2^(i+1))) (X : ZMod n)
    (ok : timesD X 2 (2*(i+1)+i)+timesD X 2 i=0) : n.Prime := by
  apply sound sh (timesD X 2 (2*(i+1))) X
  rwa [chain]

end LucasQuart

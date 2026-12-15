import LucasPi

/-! 三循环整数群环的显式平衡因式分解。 -/
namespace LucasBalanced
abbrev V := ℤ × ℤ × ℤ
def times (x y : V) : V :=
  let (a,b,c) := x
  let (d,e,f) := y
  (a*d+b*f+c*e, a*e+b*d+c*f, a*f+b*e+c*d)

def A : V := (6,3,-2)
def B : V := (6,-2,3)
def P : V := (2,-1,0)
def D : V := (2,0,-1)
def N : V := (1,1,1)
def I : V := (1,0,0)

def iter (a : V) : ℕ → V
  | 0 => I
  | m+1 => times a (iter a m)

def aug (x : V) := x.1+x.2.1+x.2.2
theorem identities :
    times A B=(49,0,0) ∧ times A N=(7,7,7) ∧ times B N=(7,7,7) ∧
    times P A=(14,0,-7) ∧ times D B=(14,-7,0) := by decide

theorem exchange (x y z w : V) :
    times (times x y) (times z w) = times (times x z) (times y w) := by
  simp only [times];ext <;> ring

theorem pair (r : ℕ) :
    times (iter A r) (iter B r)=((49:ℤ)^r,0,0) := by
  induction r with
  | zero => norm_num [iter,I,times]
  | succ r ih =>
    rw [iter,iter,exchange,identities.1,ih]
    simp [times,pow_succ,mul_comm]

theorem odd (r : ℕ) :
    times (times D (iter A r)) (iter B r) =
      (2*7^(2*r),0,-(7^(2*r))) := by
  have t : iter B r = times I (iter B r) := by simp [I,times]
  rw [t,exchange,pair]
  simp [times,D,I,pow_mul]

theorem even (r : ℕ) :
    times (iter A (r+1)) (times P (iter B r)) =
      (2*7^(2*r+1),0,-(7^(2*r+1))) := by
  rw [iter,exchange,pair]
  simp [times,A,P,pow_succ,pow_mul]; constructor <;> ring

theorem weight (x y : V) : aug (times x y)=aug x * aug y := by
  simp only [aug,times];ring

theorem balanced (r : ℕ) : aug (iter A r)=7^r ∧ aug (iter B r)=7^r := by
  induction r with
  | zero => norm_num [iter,aug,I]
  | succ r ih =>
    rw [iter,iter,weight,weight,ih.1,ih.2,pow_succ']
    exact ⟨by rfl,by rfl⟩

theorem oddDigit (d a y : ℤ) (e : d%2=1) (h : d*y=a) :
    (a-d*(a%2))/2=d*(y/2) ∧ y%2=a%2 := by
  subst a
  have u : d*y%2=y%2 := by rw [Int.mul_emod,e,one_mul,Int.emod_emod]
  rw [u,←mul_sub,show y-y%2=2*(y/2) by omega,←mul_assoc,mul_comm d, mul_assoc]
  exact ⟨by omega,rfl⟩
end LucasBalanced

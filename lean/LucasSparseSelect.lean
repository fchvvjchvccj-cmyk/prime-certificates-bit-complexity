import LucasSparseTrace

/-! 先复制原迹，再选择达标的后继阶；共享的自检在任意交换环均可交换。 -/
namespace LucasSparseSelect
open LucasTwoGate BitRace.Hidden LucasSparseTrace
variable {R : Type*} [CommRing R] {n e j l h k : ℕ}

theorem boost (x y : R) (norm : x^2-3*y^2=1) :
    let r := x^2
    let s := r^2
    let t := r*s
    x*(64*t-112*s+56*r-7)=x^7+63*x^5*y^2+315*x^3*y^4+189*x*y^6 ∧
    y*(64*t-80*s+24*r-1)=7*x^6*y+105*x^4*y^3+189*x^2*y^5+27*y^7 := by
  dsimp only
  have e : x^2=1+3*y^2 := by linear_combination norm
  constructor
  · rw [show x^7=x*(x^2)^3 by ring,show x^5=x*(x^2)^2 by ring,
      show x^3=x*x^2 by ring,e]
    ring
  rw [show x^6=(x^2)^3 by ring,show x^4=(x^2)^2 by ring,e]
  ring

theorem terminal (x : R) : P x=D x 3-D x 2+x-1 := by
  simp only [P,D];ring

theorem commute (x : R) : D (D x 2) 7=D (D x 7) 2 := by
  simp only [D];ring

theorem swap (x : R) (r i : ℕ) : timesD (timesD x 7 i) 2 r=timesD (timesD x 2 r) 7 i := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [timesD,ih,show timesD x 2 (r+1)=D (timesD x 2 r) 2 by rw [timesD]]
    generalize timesD x 2 r=y
    clear ih
    induction i with
    | zero => rfl
    | succ i hi => rw [timesD,←commute,hi,timesD]

theorem join (x : R) (i r : ℕ) :
    timesD (timesD x 7 i) 7 r=timesD x 7 (i+r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [timesD,ih,Nat.add_succ,timesD]

theorem checkpoint (x : ZMod n) (a i b : ℕ) :
    LucasSparseTrace.test (i+b) (timesD x 7 a)=LucasSparseTrace.test b (timesD x 7 (a+i)) := by
  unfold LucasSparseTrace.test
  rw [swap,swap,join,join,Nat.add_assoc]

theorem select (bnd : LucasSparseEnd.Bound j l h) (rel : j+l=e+1) (gt : 1<n)
    (shape : n+1=(8*7^(e+1))*(3*(2*7^j)^2*(8*7^(e+1))+197*(2*7^j)))
    (X : ZMod n) (le : e≤k) (eq : LucasSparseTrace.test k X=0) : n.Prime := by
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  have d : 8*7^(e+1) ∣ n+1 := ⟨_,shape⟩
  have cp : n.Coprime (8*7^(e+1)) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_right d
  have no := (Nat.Prime.coprime_iff_not_dvd pr).mp (cp.of_dvd_left dv)
  have nt : q≠2 := by intro u;apply no;rw [u];exact dvd_mul_of_dvd_left (by decide) _
  have ns : q≠7 := by intro u;apply no;rw [u];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have v := Nat.mul_dvd_mul_left 8 (pow_dvd_pow 7 (show e+1≤k+1 by omega))
  have sg := (localOrder pr dv nt ns X eq).imp (fun u => v.trans u) (fun u => v.trans u)
  apply LucasSparseEnd.prime bnd rfl _ gt shape pr dv sg
  rw [←rel,pow_add];ring
end LucasSparseSelect

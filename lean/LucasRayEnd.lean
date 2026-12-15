import LucasRaySeed

/-! 从指定整数递推到独立单字段验证。升幂坐标可用任意正确的加法链求取。 -/
namespace LucasRay
open LucasSmooth
variable {n i j k : ℕ} {K : Type} [Field K]

theorem complete (pr : n.Prime) (six : n+1=6*k) (q : n%13=11 ∨ n%13=6) :
    fixed n k=0 := by
  let : Fact n.Prime := ⟨pr⟩
  let E := AlgebraicClosure (ZMod n)
  let f := algebraMap (ZMod n) E
  apply f.injective
  unfold fixed
  rw [mapped,map_zero,map_neg,map_ofNat,map_ofNat,apply_ite f,map_neg,map_ofNat,map_ofNat]
  exact LucasPeriods.positive six q

theorem criterion (si : Support i) (sh : n+1=(i*6)^2+i*6)
    (q : n%13=11 ∨ n%13=6) :
    n.Prime ↔ fixed n ((i*6+1)*i)=0 :=
  ⟨fun h => complete h (by rw [sh];ring) q, direct si sh⟩

def pair {R : Type} [CommRing R] (a c : R) : ℕ → R × R
  | 0 => (1,0)
  | t+1 =>
    let (u,v) := pair a c t
    (a*u-c*v,c*u+(a-c)*v)

theorem coord {R : Type} [CommRing R] (w : R) (rel : w^2+w+1=0)
    (a c : R) (t : ℕ) :
    (pair a c t).1+(pair a c t).2*w=(a+c*w)^t := by
  induction t with
  | zero => simp [pair]
  | succ t ih =>
    rw [pow_succ,←ih]
    simp only [pair]
    linear_combination -c*(pair a c t).2*rel

theorem supply (w v : K) (uv : w*v=1) (s : w+v= -1) (three : (3:K)≠0)
    (a c : K) (hc : c≠0) (hi : 0 < i) (hj : 0<j) (ok : test a c (j*i)=0) :
    (pair a c j).2≠0 ∧ test ((pair a c j).1/(pair a c j).2) 1 i=0 := by
  have l := coord w (by linear_combination w*s-uv) a c j
  have r := coord v (by linear_combination v*s-uv) a c j
  have nz : 1+w≠0 := by
    rw [show 1+w= -v by linear_combination s]
    exact neg_ne_zero.mpr (right_ne_zero_of_mul_eq_one uv)
  have aw := (divide w v uv s three hc (Nat.mul_pos hj hi) ok).1
  have e := eval w v uv s a c (j*i)
  rw [ok,mul_zero,pow_mul,pow_mul,←l,←r] at e
  generalize (pair a c j).1=x at e l ⊢
  generalize (pair a c j).2=y at e l ⊢
  have yn : y≠0 := by
    intro h
    rw [h,zero_mul,add_zero] at l
    rw [h,zero_mul,zero_mul,add_zero,←one_add_mul] at e
    exact mul_ne_zero nz (pow_ne_zero i (show x≠0 by rw [l];exact pow_ne_zero j aw)) e.symm
  refine ⟨yn,?_⟩
  apply mul_left_cancel₀ nz
  rw [eval w v uv s,mul_zero,one_mul,one_mul,
    show x/y+w=(x+y*w)/y by field_simp,show x/y+v=(x+y*v)/y by field_simp,
    div_pow,div_pow,←mul_div_assoc,←add_div,←e,zero_div]

theorem special (j : ℕ) (hj : 2≤j) (res : j%6=2 ∨ j%6=4 ∨ j%6=5)
    (sh : n+1=36^j*(36^j+1)) :
    n.Prime ↔ fixed n ((n+1)/6)=0 := by
  let t := 6^(2*j-1)
  have ht : Support t := by
    have h := supported (2*j-1) (2*j-1)
    rwa [←mul_pow,show 2*3=6 by decide] at h
  have u : 36^j=t*6 := by
    unfold t
    rw [show 36=(6:ℕ)^2 by decide,←pow_mul,←pow_succ,Nat.sub_add_cancel (by omega)]
  have q := LucasBlendEnd.seedResidue j res
  unfold Nat.ModEq at q
  rw [show (36^j)^2+36^j=n+1 by rw [sh];ring] at q
  have qq : n%13=11 ∨ n%13=6 := by split at q <;> omega
  have e : n+1=(t*6)^2+t*6 := by rw [sh,u];ring
  rw [criterion ht e qq,show (n+1)/6=(t*6+1)*t by
    rw [show n+1=(t*6+1)*t*6 by rw [e];ring,Nat.mul_div_cancel _ (by decide)]]

end LucasRay

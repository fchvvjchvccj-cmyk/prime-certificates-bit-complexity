import LucasQuartPure
namespace LucasQuart
open BitRace.Hidden LucasBraid LucasTwoGate
variable {K : Type} [Field K] {x u y v : K} {i p : ℕ}

def target (i : ℕ) := 3*2^(i+2)
def conic {R : Type} [CommRing R] (a b : R) := a^2+b^2-a*b-3

theorem sixth (two : (2:K)≠0) (three : (3:K)≠0) (m : x*u=1)
    (h : x^(2^(i+1))+u^(2^(i+1))=1) : orderOf x=target i := by
  have a : x^(2^(i+1))*u^(2^(i+1))=1 := by rw [←mul_pow,m,one_pow]
  have j : (x^(2^(i+1)))^2+1=x^(2^(i+1)) := by linear_combination x^(2^(i+1))*h-a
  have l : (x^(2^(i+1)))^3= -1 := by linear_combination (x^(2^(i+1))+1)*j
  have e : (x^(2^(i+1)))^6=1 := by rw [show 6=3*2 by decide,pow_mul,l];ring
  have z := orderOf_dvd_of_pow_eq_one e
  have b : orderOf (x^(2^(i+1)))=6 := by
    have h1 : ¬orderOf (x^(2^(i+1))) ∣ 3 := by
      rw [orderOf_dvd_iff_pow_eq_one,l]
      exact fun a => two (by linear_combination -a)
    have h2 : ¬orderOf (x^(2^(i+1))) ∣ 2 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      intro q
      have r : x^(2^(i+1))=2 := by linear_combination q-j
      rw [r] at q
      exact three (by linear_combination q)
    generalize orderOf (x^(2^(i+1)))=d at *
    have s := Nat.le_of_dvd (by decide) z
    interval_cases d <;> norm_num at *
  rw [BitRace.Coupled.restore (by positivity) (fun q pr d => (pr.dvd_of_dvd_pow d).trans (by decide : 2 ∣ 6))] at b
  rw [b,target,pow_succ 2 (i+1)];ring

theorem factor (a : x*u=1) (b : y*v=1) :
    conic (x+u) (y+v)=(x*y+u*v-1)*(x*v+u*y-1) := by
  obtain ⟨s,t⟩ := pairSum a b
  unfold conic
  linear_combination s-t

variable [Fact p.Prime] [CharP K p]

theorem good (two : (2:K)≠0) (three : (3:K)≠0) (a : x*u=1) (b : y*v=1)
    (s : (x+u)^p=x+u) (t : (y+v)^p=y+v)
    (ok : (x*y)^(2^(i+1))+(u*v)^(2^(i+1))=1) :
    target i ∣ p*p-1 ∧
    (x^(2^(i+1))+u^(2^(i+1))+(y^(2^(i+1))+v^(2^(i+1)))+3≠0 →
      target i ∣ p-1 ∨ target i ∣ p+1) := by
  have ax := flip a s
  have byv := flip b t
  have m : x*y*(u*v)=1 := by rw [mul_mul_mul_comm,a,b,one_mul]
  have eq := sixth two three m ok
  constructor
  · rw [←eq]
    apply orderOf_dvd_of_pow_eq_one
    have ep : 0<p := (Fact.out : p.Prime).pos
    apply mul_right_cancel₀ (show x*y≠0 by intro h;rw [h,zero_mul] at m;exact zero_ne_one m)
    rw [←pow_succ,Nat.sub_add_cancel (by nlinarith : 1≤p*p),pow_mul,mul_pow,one_mul]
    rcases ax with ⟨r,h⟩|⟨r,h⟩ <;> rcases byv with ⟨z,f⟩|⟨z,f⟩ <;> rw [r,z,mul_pow] <;> first | rw [r,z] | rw [r,f] | rw [h,z] | rw [h,f]
  intro valid
  have other (w : (x*y+u*v)^p=x*v+u*y) : target i ∣ p-1 ∨ target i ∣ p+1 := by
    have e : timesD (x*y+u*v) 2 (i+1)=1 := by rw [evalTimes m];exact ok
    have q := congrArg (frobenius K p) e
    rw [mapTimes,map_one,frobenius_def,w,evalTimes (show x*v*(u*y)=1 by rw [mul_mul_mul_comm,a,mul_comm v,b,one_mul])] at q
    rw [mul_pow,mul_pow] at ok q
    have aa : x^(2^(i+1))*u^(2^(i+1))=1 := by rw [←mul_pow,a,one_pow]
    have bb : y^(2^(i+1))*v^(2^(i+1))=1 := by rw [←mul_pow,b,one_pow]
    obtain ⟨j,k⟩ := pairSum aa bb
    rw [ok,q] at j k
    generalize hx : x^(2^(i+1))+u^(2^(i+1))=X at j k valid
    generalize hy : y^(2^(i+1))+v^(2^(i+1))=Y at j k valid
    have d : (X+Y-3)*(X+Y+3)=0 := by linear_combination -2*j-k
    have r := (mul_eq_zero.mp d).resolve_right valid
    have l : (X-1)*(Y-1)=0 := by linear_combination -j-r
    rcases mul_eq_zero.mp l with l|l
    · rw [←sixth two three a (hx.trans (sub_eq_zero.mp l))]
      exact sign a s
    rw [←sixth two three b (hy.trans (sub_eq_zero.mp l))]
    exact sign b t
  rw [←eq]
  rcases ax with ⟨r,h⟩|⟨r,h⟩ <;> rcases byv with ⟨z,f⟩|⟨z,f⟩
  · apply sign m;rw [add_pow_char,mul_pow,mul_pow,r,h,z,f]
  · rw [eq];exact other (by rw [add_pow_char,mul_pow,mul_pow,r,h,z,f])
  · rw [eq];exact other (by rw [add_pow_char,mul_pow,mul_pow,r,h,z,f,add_comm])
  apply sign m;rw [add_pow_char,mul_pow,mul_pow,r,h,z,f,add_comm]

end LucasQuart

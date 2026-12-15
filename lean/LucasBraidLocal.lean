import LucasBraid

namespace LucasBraid
open LucasTwoGate BitRace.Hidden LucasDeltaFast
variable {K : Type} [Field K] {x u y v : K} {p k : ℕ}

theorem bridge (a : x*u=1) (k : ℕ) :
    front k (x+u)=x^(8*7^k)+u^(8*7^k) := by
  have h : x^(2^3)*u^(2^3)=1 := by rw [←mul_pow,a,one_pow]
  unfold front
  rw [evalTimes a,evalTimes h,←pow_mul,←pow_mul,show 2^3=(8:ℕ) by decide]

theorem dual (a : x*u=1) (b : y*v=1)
    (ok : six (front k (x+u)) (-(front k (y+v)))=0) :
    let f := P (front k (x*y+u*v))
    let g := P (front k (x*v+u*y))
    f*g=0 ∧ (f=0 → g=0 → guard (front k (x+u))=0) := by
  have A : x^(8*7^k)*u^(8*7^k)=1 := by rw [←mul_pow,a,one_pow]
  have B : y^(8*7^k)*v^(8*7^k)=1 := by rw [←mul_pow,b,one_pow]
  have c : x*y*(u*v)=1 := by rw [mul_mul_mul_comm,a,b,one_mul]
  have d : x*v*(u*y)=1 := by rw [mul_mul_mul_comm,a,mul_comm v,b,one_mul]
  rw [bridge a,bridge b,branch A B] at ok
  dsimp only
  rw [bridge a,bridge c,bridge d,mul_pow,mul_pow,mul_pow,mul_pow]
  exact ⟨ok,collide A B⟩

variable [Fact p.Prime] [CharP K p]

theorem flip (a : x*u=1) (s : (x+u)^p=x+u) :
    (x^p=x ∧ u^p=u) ∨ (x^p=u ∧ u^p=x) := by
  rw [add_pow_char] at s
  have e : x^p*u^p=1 := by rw [←mul_pow,a,one_pow]
  have r : (x^p-x)*(x^p-u)=0 := by linear_combination x^p*s-e+a
  rcases mul_eq_zero.mp r with h|h
  · left;exact ⟨sub_eq_zero.mp h,by linear_combination s-h⟩
  right
  exact ⟨sub_eq_zero.mp h,by linear_combination s-h⟩

theorem one {Z : K} (two : (2:K)≠0) (seven : (7:K)≠0) (a : x*u=1) (b : y*v=1)
    (s : (x+u)^p=x+u) (t : (y+v)^p=y+v)
    (ok : P (front k (x*y+u*v))=0)
    (bad : P (front k (x*v+u*y))=0 → Z=0) :
    rank 1 k ∣ p*p-1 ∧
    (Z≠0 → rank 1 k ∣ p-1 ∨ rank 1 k ∣ p+1) := by
  have ax := flip a s
  have byv := flip b t
  have m : x*y*(u*v)=1 := by rw [mul_mul_mul_comm,a,b,one_mul]
  have eq := (exactGate two seven m 1 k).mp ok
  rw [←eq]
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    have ep : 0<p := (Fact.out : p.Prime).pos
    apply mul_right_cancel₀ (show x*y≠0 by intro h;rw [h,zero_mul] at m;exact zero_ne_one m)
    rw [←pow_succ,Nat.sub_add_cancel (by nlinarith : 1≤p*p),pow_mul,mul_pow,one_mul]
    rcases ax with ⟨r,h⟩|⟨r,h⟩ <;> rcases byv with ⟨z,f⟩|⟨z,f⟩ <;> rw [r,z,mul_pow] <;> first | rw [r,z] | rw [r,f] | rw [h,z] | rw [h,f]
  intro good
  have no (w : (x*y+u*v)^p=x*v+u*y) : False := by
    apply good
    apply bad
    generalize x*y+u*v=z at ok w
    have q := congrArg (frobenius K p) ok
    unfold P front at q ⊢
    simp only [map_add,map_one,map_sub,map_mul,map_pow,map_ofNat,map_zero,mapTimes] at q
    rw [←w];exact q
  apply sign m
  rcases ax with ⟨r,h⟩|⟨r,h⟩ <;> rcases byv with ⟨z,f⟩|⟨z,f⟩
  · rw [add_pow_char,mul_pow,mul_pow,r,h,z,f]
  · exact (no (by rw [add_pow_char,mul_pow,mul_pow,r,h,z,f])).elim
  · exact (no (by rw [add_pow_char,mul_pow,mul_pow,r,h,z,f,add_comm])).elim
  rw [add_pow_char,mul_pow,mul_pow,r,h,z,f,add_comm]

end LucasBraid

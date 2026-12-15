import tools.e3.JointAlgebra
namespace BitRace.Sync
open Signed Probe

section
variable {R : Type} [CommRing R] {x y g : R} {k r a t d : ℕ}

theorem norm (u v i : R) (h : i^2 = -1) :
    (u+v*i)*(u-v*i)=u^2+v^2 := by linear_combination -v^2*h

theorem detect (h : x*y=1) : (1-x)*(1-y)=2-(x+y) := by linear_combination h

theorem keep (h : g^k=1) (e : d*r=k) (m : r ∣ a) :
    (x*g^d)^a=x^a := by
  obtain ⟨l,rfl⟩ := m
  rw [mul_pow,← pow_mul,← mul_assoc,e,pow_mul g,h,one_pow,mul_one]

theorem fixTag (h : x^a=1) (e : d*a=k*t) : (x*g^d)^a=(g^k)^t := by
  rw [mul_pow,h,one_mul,← pow_mul,e,pow_mul]

theorem update (w : x^a=1) (h : g^k=1) (e : d*r=k) (m : r ∣ a) :
    (x*g^d)^a=1 := (keep h e m).trans w

theorem joint (h : x^(k+1)=y) (c : y^(k+1)=x) (u : IsUnit (x*y)) :
    (x*y)^k=1 ∧ x^(k+2)=y^(k+2) := by
  constructor
  · apply u.mul_left_cancel
    rw [← pow_succ',mul_pow,h,c,mul_comm,mul_one]
  rw [pow_succ x (k+1),pow_succ y (k+1),h,c,mul_comm]

end

section
variable {K : Type} [Field K] {x y : K} {q j a : ℕ}

theorem exactTwo (ne : (-1:K)≠1) (top : x^(2^j)= -1) :
    orderOf x=2^(j+1) := by
  have h : x^(2^(j+1))=1 := by rw [pow_succ,pow_mul,top]; ring
  have d := orderOf_dvd_of_pow_eq_one h
  have miss : ¬orderOf x ∣ 2^(j+1)/2 := by
    rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),orderOf_dvd_iff_pow_eq_one,top]
    exact ne
  exact Nat.dvd_antisymm d (liftOrder Nat.prime_two d miss
    (dvd_pow_self 2 (by omega)) _ dvd_rfl)

theorem localDir (ne : (-1:K)≠1) (top : x^(2^j)= -1) (h : x*y=1)
    (pos : 1≤q) (frob : x^q=x ∨ x^q=y) : 2^(j+1) ∣ q-1 ∨ 2^(j+1) ∣ q+1 := by
  rw [← exactTwo ne top]
  rcases frob with f|f
  · left
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one h)
    rw [← pow_succ,Nat.sub_add_cancel pos,f,one_mul]
  right
  apply orderOf_dvd_of_pow_eq_one
  rw [pow_succ,f,mul_comm,h]

theorem tag (h : x*y=1) (u : 2-(x^a+y^a)≠0) : ¬orderOf x ∣ a := by
  rw [orderOf_dvd_iff_pow_eq_one]
  intro e
  apply u
  rw [← detect (show x^a*y^a=1 by rw [← mul_pow,h,one_pow]),e,sub_self,zero_mul]

end

/-- 代数层给每一处的分支关系。排除器只需覆盖最小素因子。 -/
theorem sound {n A : ℕ} (big : 1<n)
    (all : ∀ q : ℕ, q.Prime → q ∣ n → Side A q)
    (clear : Clear A n) : n.Prime := by
  by_contra bad
  have pr := Nat.minFac_prime (show n≠1 by omega)
  have d := Nat.minFac_dvd n
  exact clear _ d pr.one_lt (Nat.minFac_sq_le_self (by omega) bad) (all _ pr d)

theorem tracePrime {n j h T : ℕ} (big : 1<n) (odd : Odd n)
    (dv : 2^j ∣ 4*h) (hit : D (T:ZMod n) h=0) (c : Clear (2^j) n) :
    n.Prime := sound big (fun _ pr d => auxOrder odd pr d dv hit) c

end BitRace.Sync

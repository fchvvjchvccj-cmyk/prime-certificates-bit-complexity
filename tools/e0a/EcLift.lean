import EcNorm

namespace BitRace.Ec

variable {R : Type*} [CommRing R]

theorem ann {P : Type*} [AddCommGroup P] [Module R P] (p : P) (r e k : R)
    (full : ∀ a : R, a • p = 0 ↔ k ∣ a) (frob : r • p=e • p) :
    k ∣ r-e := by
  apply (full _).mp
  rw [sub_smul, frob, sub_self]

theorem oriented (r e k i : R) (h : k ∣ r-e) (inv : i*e=1) :
    k ∣ i*r-1 := by
  rw [←inv,←mul_sub]
  exact dvd_mul_of_dvd_right h _

theorem partner (r g k : R) (a : k ∣ r-1) (b : k ∣ r*g-1) :
    k ∣ g-1 := by
  convert dvd_sub b (dvd_mul_of_dvd_left a g) using 1
  ring

theorem root (x y z k r : R) (a : z=x+y+k*x*y) (b : r=1+k*x) :
    r ∣ x-z := by
  refine ⟨-y, ?_⟩
  rw [a,b]
  ring

theorem row (x z r p c : R) (a : r ∣ p) (b : r ∣ x-z) (h j : ℕ) :
    r^h ∣ c*p^(h-j)*(x-z)^j := by
  rw [mul_assoc]
  apply dvd_mul_of_dvd_right
  exact dvd_trans (pow_dvd_pow r (show h≤h-j+j by omega))
    (by rw [pow_add];exact mul_dvd_mul (pow_dvd_pow_of_dvd a _) (pow_dvd_pow_of_dvd b _))

theorem lattice (x z r p : R) (a : r ∣ p) (b : r ∣ x-z) (h D : ℕ) (c : ℕ → R) :
    r^h ∣ ∑ j ∈ Finset.range D, c j*p^(h-j)*(x-z)^j :=
  Finset.dvd_sum fun j _ => row _ _ _ _ _ a b h j

theorem noBaseD {K : Type*} [Field K] (x z : K) (h : x≠0 ∨ z≠0)
    (a : (64:K)≠0) (b : (9:K)≠0) : dx x z≠0 ∨ dz x z≠0 := by
  by_contra! f
  unfold dx dz at f
  rcases mul_eq_zero.mp f.2 with s|s
  · have u := (mul_eq_zero.mp s).resolve_left a
    rw [u] at f h
    simp at f h
    exact h f
  · have u : x+z=0 := by simpa using s
    have v : x= -z := eq_neg_of_add_eq_zero_left u
    rw [v] at f h
    have w : z≠0 := by simpa using h
    exact (mul_ne_zero (neg_ne_zero.mpr w)
      (pow_ne_zero 3 (show -z-8*z≠0 by rw [show -z-8*z= -(9*z) by ring];exact neg_ne_zero.mpr (mul_ne_zero b w)))) f.1

theorem noBaseL {K : Type*} [Field K] (x z : K) (h : x≠0 ∨ z≠0)
    (a : (27:K)≠0) (b : (4:K)≠0) : lx x z≠0 ∨ lz x z≠0 := by
  by_contra! f
  unfold lx lz at f
  have u : x+4*z=0 := by simpa using f.1
  rcases mul_eq_zero.mp f.2 with s|s
  · have t : x=0 := by simpa using ((mul_eq_zero.mp s).resolve_left a)
    rw [t,zero_add] at u
    exact h.elim (· t) (· ((mul_eq_zero.mp u).resolve_left b))
  · rw [s,mul_zero,add_zero] at u
    exact h.elim (· u) (· s)

end BitRace.Ec

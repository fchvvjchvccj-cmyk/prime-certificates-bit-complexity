import PlusCycle
namespace BitRace.Plus

theorem three {x y : ℕ} (p : Path 8 3 x y) :
    (x%378=0 ∧ y%378=3) ∨ (x%378=3 ∧ y%378=24) ∨
    (x%378=24 ∧ y%378=189) ∨ (x%378=189 ∧ y%378=354) ∨
    (x%378=354 ∧ y%378=375) ∨ (x%378=375 ∧ y%378=0) := by
  induction p with
  | base => decide
  | next _ h ih => rcases ih with t|t|t|t|t|t <;> omega

theorem two {a H m : ℕ} (hh : H=3*4^m) (eq : a^2+H^2=3*a*H+3+1) : False := by
  have z : (2*(a:ℤ)-3*H)^2=5*(H:ℤ)^2+16 := by
    have t : (a:ℤ)^2+H^2=3*a*H+3+1 := by exact_mod_cast eq
    linear_combination 4*t
  have l : ((H:ℤ):ZMod 17)^2=9 ∨ ((H:ℤ):ZMod 17)^2=8 := by
    rw [hh];push_cast
    clear z eq hh
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ (4:ZMod 17) m,←mul_assoc,mul_pow]
      rcases ih with h|h <;> rw [h] <;> decide
  have t : ∀ x : ZMod 17, x^2≠5*9+16 ∧ x^2≠5*8+16 := by decide
  generalize 2*(a:ℤ)-3*H=v at z
  have c := congrArg (fun v : ℤ => (v:ZMod 17)) z
  push_cast at c
  push_cast at l
  rcases l with h|h
  · rw [h] at c;exact (t v).1 c
  · rw [h] at c;exact (t v).2 c

theorem data {k d x y : ℕ} (p : Path k d x y) (e : d^2=k+1) :
    x^2+y^2=k*x*y+k+1 := by
  induction p with
  | base => simpa
  | @next x y z _ h ih => nlinarith [congrArg (· *x) h,congrArg (· *z) h]

theorem smooth (m : ℕ) : Clean (3*4^(m+1)) := by
  intro a k d ap l e _ p
  have b : 2≤d := by by_contra! g;nlinarith
  by_cases de : 2 ∣ d
  · by_cases g : 4≤d
    · exact evenLarge p rfl l e ap de g
    rw [show d=2 by omega] at e
    rw [show k=3 by omega] at p
    have u : d=2 := by omega
    subst d
    exact two rfl (data p rfl)
  have u := (common p).2
  have c := (Nat.prime_two.coprime_iff_not_dvd.mpr de).symm.pow_right (2*(m+1))
  rw [pow_mul] at c
  have i := c.dvd_of_dvd_mul_right u
  have j := (Nat.dvd_prime (show Nat.Prime 3 by decide)).mp i
  have g : d=3 := by omega
  subst d
  rw [show k=8 by omega] at p
  have r (v : ℕ) : 3*4^(v+1)%378=12 ∨ 3*4^(v+1)%378=48 ∨ 3*4^(v+1)%378=192 := by
    induction v with
    | zero => decide
    | succ v ih => rw [pow_succ 4 (v+1),←mul_assoc]; omega
  have := three p
  specialize r m
  omega
end BitRace.Plus

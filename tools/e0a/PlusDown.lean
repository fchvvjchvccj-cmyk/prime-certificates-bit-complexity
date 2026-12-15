import StarLegacy

/-! 正向整数下降。用归纳闭包记录逆推，供任意模数复用。 -/
namespace BitRace.Plus

inductive Path (k d : ℕ) : ℕ → ℕ → Prop
  | base : Path k d 0 d
  | next {x y z} : Path k d x y → x+z=k*y → Path k d y z

theorem down {k x y : ℕ} (lo : 3≤k) (le : x≤y)
    (eq : x^2+y^2=k*x*y+k+1) :
    ∃ d, d^2=k+1 ∧ Path k d x y := by
  by_cases h : x=0
  · subst x
    exact ⟨y,by simpa using eq,.base⟩
  have a : y≤k*x := by
    by_contra! g
    have t : k≤k*x := by nlinarith [show 1≤x by omega]
    nlinarith [Nat.mul_le_mul_right y (show k*x+1≤y by omega)]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le a
  have lt : z<x := by
    by_contra! g
    have e := Nat.mul_le_mul_left x (show 3*x≤k*x by nlinarith)
    nlinarith [congrArg (· *y) hz,congrArg (· *x) hz,Nat.mul_le_mul_right (y-x) g,
      Nat.mul_le_mul_left z (show y-x+x=y by omega).le,
      Nat.mul_le_mul_left x (show y-x+x=y by omega).ge,
      Nat.mul_le_mul_left x le,Nat.mul_le_mul_left y g]
  have v : z^2+x^2=k*z*x+k+1 := by
    nlinarith [congrArg (· *y) hz,congrArg (· *z) hz]
  obtain ⟨d,i,p⟩ := down lo lt.le v
  exact ⟨d,i,.next p (by omega)⟩
termination_by x

theorem common {k d x y : ℕ} (p : Path k d x y) : d ∣ x ∧ d ∣ y := by
  induction p with
  | base => exact ⟨dvd_zero _,dvd_refl _⟩
  | @next x y z p h ih =>
    have e := dvd_mul_of_dvd_right ih.2 k
    rw [←h] at e
    exact ⟨ih.2,(Nat.dvd_add_right ih.1).mp e⟩

theorem reduce {a b H : ℕ} (h : 2≤H) (ap : 0<a) (ab : a≤b)
    (shape : (1+a*H)*(1+b*H)+H^2=H^4+1) :
    ∃ k d, 3≤k ∧ d^2=k+1 ∧ d<H ∧ Path k d a H ∧ a+b=k*H := by
  have e : a+b+(a*b+1)*H=H^2*H := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<H)
    nlinarith
  have g : a*b+1≤H^2 := by
    exact le_of_mul_le_mul_right (show (a*b+1)*H≤H^2*H by omega) (by omega)
  obtain ⟨k,f⟩ := Nat.exists_eq_add_of_le g
  have sum : a+b=k*H := by nlinarith [congrArg (· *H) f]
  have u : a<H := by nlinarith
  have v : a^2+H^2=k*a*H+k+1 := by nlinarith [congrArg (· *a) sum]
  have l : 3≤k := by
    by_contra! bad
    rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl|rfl|rfl
    · simp at sum;omega
    · nlinarith [sq_nonneg ((2*(a:ℤ))-H)]
    · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le u.le
      have t3 : t^2=3 := by nlinarith [congrArg (· ^2) ht,congrArg (· *a) ht]
      by_cases t1 : t≤1 <;> nlinarith
  obtain ⟨d,i,p⟩ := down l u.le v
  exact ⟨k,d,l,i,lt_of_le_of_lt (Nat.le_of_dvd ap (common p).1) u,p,sum⟩

end BitRace.Plus

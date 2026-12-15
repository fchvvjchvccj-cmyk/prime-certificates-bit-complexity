import TriFive

/-! 四个辅助素数的有向因子不可能。 -/
namespace BitRace.Tri

theorem fiveSquare (x y : ℕ) (eq : x^2=5*y^2) : y=0 := by
  by_contra ne
  have nz : x≠0 := by intro z;rw [z] at eq; simp at eq;omega
  have p : Nat.Prime 5 := by decide
  have a := congrArg (fun t : ℕ => t.factorization 5) eq
  rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 ne),
    Nat.factorization_pow,Nat.factorization_pow,Finsupp.add_apply,
    Finsupp.smul_apply,Finsupp.smul_apply,p.factorization_self] at a
  simp only [smul_eq_mul] at a
  omega

set_option maxHeartbeats 1500000 in
theorem shortAux {B K a b : ℕ} {i : ℤ}
    (pos : 0<K) (big : 16*K^2<B) (ap : 1≤a) (bp : 1≤b)
    (sg : i=1 ∨ i= -1)
    (eq : (a:ℤ)*b*B+(a:ℤ)+b=(K:ℤ)^2*B+i*K ∨
          (a:ℤ)*b*B+(b:ℤ)-a=(K:ℤ)^2*B+i*K) : False := by
  have cap : (16:ℤ)*K^2<B := by exact_mod_cast big
  have p : (1:ℤ)≤K := by exact_mod_cast pos
  have u : (1:ℤ)≤a := by exact_mod_cast ap
  have v : (1:ℤ)≤b := by exact_mod_cast bp
  have aa : (a:ℤ)≤(a:ℤ)*b := by nlinarith
  have bb : (b:ℤ)≤(a:ℤ)*b := by nlinarith
  have d : (a:ℤ)*b≤2*(K:ℤ)^2 := by
    by_contra! bad
    have z := mul_le_mul_of_nonneg_right bad.le (show 0≤(B:ℤ)-2 by nlinarith)
    rcases sg with rfl|rfl <;> rcases eq with e|e <;> nlinarith [mul_le_mul_of_nonneg_left
      (show 5≤(B:ℤ) by nlinarith) (sq_nonneg (K:ℤ))]
  have same : (a:ℤ)*b-(K:ℤ)^2=0 := by
    apply gap (H:=(B:ℤ)) (by nlinarith) <;>
      rcases sg with rfl|rfl <;> rcases eq with e|e <;> nlinarith
  have mul := congrArg (· * (B:ℤ)) same
  rcases eq with e|e
  · rcases sg with rfl|rfl
    · have q : (a:ℤ)+b=K := by linarith
      nlinarith [sq_nonneg ((a:ℤ)-b),congrArg (fun z : ℤ => z^2) q]
    · linarith
  · have k : ((a:ℤ)+b)^2=5*(K:ℤ)^2 := by
      rcases sg with rfl|rfl
      · have q : (b:ℤ)-a=K := by linarith
        nlinarith [congrArg (fun z : ℤ => z^2) q]
      · have q : (b:ℤ)-a= -(K:ℤ) := by linarith
        nlinarith [congrArg (fun z : ℤ => z^2) q]
    exact pos.ne' (fiveSquare (a+b) K (by exact_mod_cast k))

end BitRace.Tri

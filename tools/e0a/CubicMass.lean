import CubicSymbol

/-! 在三元群卷积中保留总质量与一个有符号差值，不把零符号误算为命中。 -/
namespace BitRace.Triad

structure Law where
  same : ℤ
  side : ℤ

def Law.mass (p : Law) := p.same + 2*p.side
def Law.bias (p : Law) := p.same - p.side
def Law.join (p q : Law) : Law :=
  ⟨p.same*q.same+2*p.side*q.side,p.same*q.side+p.side*q.same+p.side*q.side⟩

theorem convolution (p q : Law) :
    (p.join q).mass=p.mass*q.mass ∧ (p.join q).bias=p.bias*q.bias := by
  simp only [Law.mass, Law.join, Law.bias]
  constructor <;> ring

theorem orthogonal (L : List Law) :
    3*(L.foldr Law.join ⟨1,0⟩).same =
    (L.map Law.mass).prod + 2*(L.map Law.bias).prod := by
  have all : (L.foldr Law.join ⟨1,0⟩).mass = (L.map Law.mass).prod ∧
      (L.foldr Law.join ⟨1,0⟩).bias = (L.map Law.bias).prod := by
    induction L with
    | nil => simp [Law.mass,Law.bias]
    | cons p L ih =>
      simp only [List.foldr_cons,List.map_cons,List.prod_cons]
      rw [← ih.1,← ih.2]
      exact convolution _ _
  rw [← all.1,← all.2,Law.mass,Law.bias]
  ring

theorem sharpMass {M P : ℚ} (m : M≤1)
    (shape : P≤M/3 ∨ P≤(M+2/55)/3 ∨ (M≤5/7 ∧ P≤(M+2/35)/3)) :
    P ≤ 19/55 := by
  rcases shape with h|h|⟨h,g⟩ <;> linarith

theorem noCandidate {n : ℕ} (large : 3<n) (six : n.Coprime 6)
    {pass : ℕ → Prop} (hits : ∀ q : ℕ, q.Prime → q ∣ n → pass q)
    (empty : ∀ d : ℕ, 2 ≤ d → d^2 ≤ n → d.Coprime 6 →
      (∀ x : ℕ, d ≠ x^3) → ¬ pass d) : n.Prime := by
  by_contra np
  obtain ⟨p,pp,dv,lim⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p^2 ≤ n :=
    ⟨_,Nat.minFac_prime (by omega),Nat.minFac_dvd _,Nat.minFac_sq_le_self (by omega) np⟩
  refine empty p pp.two_le lim (six.of_dvd_left dv) ?_ (hits p pp dv)
  intro x e
  have l := pp.two_le
  have big : 1 < x := by
    by_contra! h
    interval_cases x <;> simp_all
  have dd : x ∣ p := e.symm ▸ dvd_pow_self _ (by decide : 3≠0)
  have eq := (pp.eq_one_or_self_of_dvd x dd).resolve_left (by omega)
  nlinarith [Nat.mul_le_mul_left x (show 2≤x^2 by nlinarith)]

end BitRace.Triad

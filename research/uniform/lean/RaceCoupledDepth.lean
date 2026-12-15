import RaceCoupledScreen

/-! 按乘法深度分级。任意域常数可用，线性组合免费。 -/
namespace BitRace.Coupled
open Polynomial
variable {K : Type} [Field K]

inductive Layer (K : Type) [Field K] : ℕ → K[X] → Prop
  | input : Layer K 0 X
  | value (a : K) : Layer K 0 (C a)
  | wait {j p} (h : Layer K j p) : Layer K (j+1) p
  | linear {j p q} (a b : K) (l : Layer K j p) (r : Layer K j q) :
      Layer K j (C a*p+C b*q)
  | times {j p q} (l : Layer K j p) (r : Layer K j q) : Layer K (j+1) (p*q)

theorem degree {p : K[X]} {j : ℕ} (h : Layer K j p) : p.natDegree ≤ 2^j := by
  induction h with
  | input | value => simp
  | wait _ ih => rw [pow_succ];omega
  | linear _ _ _ _ l r =>
    exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans l)
      ((natDegree_C_mul_le ..).trans r))
  | times _ _ l r =>
    rw [pow_succ,mul_two]
    exact natDegree_mul_le.trans (Nat.add_le_add l r)

theorem joint {a b f : K[X]} {g v : ℕ} (A : Layer K g a) (B : Layer K g b)
    (F : Layer K v f) (nf : f≠0) (nc : ∀ y : K, a-C y*b≠0)
    (s : Finset K) (hit : ∀ x ∈ s, ∃ y, f.eval y=0 ∧ a.eval x=y*b.eval x) :
    s.card ≤ 2^(g+v) := by
  rw [pow_add]
  exact (rational a b f nf nc (degree A) (degree B) hit).trans (Nat.mul_le_mul_left _ (degree F))

theorem bits {b c d r t l : ℕ}
    (pay : 3*d ≤ 2*b+48+2*c) (poly : CM.U b*(t+1) ≤ 2^l)
    (many : 2^b < CM.U b*(2^r*((t+1)*2^d))) :
    b < 3*r+3*l+48+2*c := by
  have gap : 2^b < 2^(l+r+d) := by
    rw [pow_add,pow_add]
    apply many.trans_le
    rw [show CM.U b*(2^r*((t+1)*2^d))=CM.U b*(t+1)*2^r*2^d by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ poly)
  have : b<l+r+d := by
    by_contra! bad
    exact gap.not_ge (Nat.pow_le_pow_right (by decide) bad)
  omega

/-- 两端均须给出互不复用的实际时刻。 -/
theorem paid {b c g v G V : ℕ}
    (gen : Fin g × Fin (2*b-c) ↪ Fin G) (ver : Fin v × Fin (2*b-c) ↪ Fin V)
    (hg : G ≤ CM.U b) (hv : V < CM.V b) :
    (2*b-c)*(g+v) ≤ CM.U b + CM.V b := by
  have a := Fintype.card_le_of_embedding gen
  have z := Fintype.card_le_of_embedding ver
  simp only [Fintype.card_prod,Fintype.card_fin] at a z
  rw [mul_comm,add_mul]
  omega
end BitRace.Coupled

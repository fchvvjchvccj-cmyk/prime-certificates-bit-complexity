import tools.e3.ForcePublic

/-! 共用同一个轨道指数。只要一个素因子受约束就足够给出局部模数上界。 -/
namespace BitRace.Force
variable {n p M A : ℕ}

def phi (x : ℕ) := x^2+x+1

theorem turned (top : M ∣ phi n) (h : p ≡ n^2 [MOD M]) : M ∣ phi p := by
  have ht := Nat.modEq_zero_iff_dvd.mpr top
  have e : phi p ≡ (phi n)*(n^2+1-n) [MOD M] := by
    have a := ((h.pow 2).add h).add_right 1
    have z : phi n * (n^2+1-n) = (n^2)^2+n^2+1 := by
      have le : n ≤ n^2+1 := by nlinarith
      apply Nat.add_right_cancel (m:=phi n*n)
      rw [← mul_add,Nat.sub_add_cancel le]
      unfold phi
      ring
    rw [z]
    exact a
  apply Nat.modEq_zero_iff_dvd.mp
  exact e.trans (by simpa only [zero_mul] using ht.mul_right (n^2+1-n))

theorem alternatives (hp : 1 < p) (top : M ∣ phi n)
    (orb : p ≡ 1 [MOD M] ∨ p ≡ n [MOD M] ∨ p ≡ n^2 [MOD M]) :
    M ∣ p-1 ∨ M ∣ phi p := by
  rcases orb with h|h|h
  · exact .inl ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp h.symm)
  · exact .inr (Nat.modEq_zero_iff_dvd.mp ((((h.pow 2).add h).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr top)))
  · exact .inr (turned top h)

theorem cap (hp : p.Prime) (bound : p-1 ∣ A) (ha : 0 < A) (top : M ∣ phi n)
    (orb : p ≡ 1 [MOD M] ∨ p ≡ n [MOD M] ∨ p ≡ n^2 [MOD M]) :
    M ≤ phi (A+1) := by
  have le : p ≤ A+1 := by have := Nat.le_of_dvd ha bound;omega
  rcases alternatives hp.one_lt top orb with h|h
  · have := Nat.le_of_dvd (by have := hp.one_lt;omega : 0 < p-1) h
    unfold phi;omega
  · apply (Nat.le_of_dvd (by unfold phi;omega : 0 < phi p) h).trans
    unfold phi
    gcongr

end BitRace.Force

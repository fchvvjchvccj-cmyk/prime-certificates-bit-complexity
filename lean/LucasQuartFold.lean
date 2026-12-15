import LucasQuartGate
import LucasRadixRange
namespace LucasQuart
open LucasRadix LucasTwoGate

theorem shortSquare {R : Type} [CommRing R] (x y z : R) (hz : z^2+z=1) :
    (x+y*z)^2-2=x*(x+2*y)-y*(2*x-y)-2+y*(2*x-y)*z := by
  linear_combination y^2*hz

theorem chain {R : Type} [CommRing R] (x : R) (i j : ℕ) :
    timesD (timesD x 2 i) 2 j = timesD x 2 (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [timesD,ih,Nat.add_succ,timesD]

theorem twice {Z : ℤ} (p : 64≤Z) (v : ℤ × ℤ)
    (a : |v.1|≤12*Z*Z) (b : |v.2|≤12*Z*Z) :
    let z := sweep Z 1 1 (sweep Z 1 1 v)
    |z.1|≤2*Z ∧ |z.2|≤2*Z := by
  have pos : 0<Z := by omega
  have step (m : ℤ) (u : ℤ × ℤ) (r : |u.1|≤ m*Z) (s : |u.2|≤ m*Z) :
      |(sweep Z 1 1 u).1|≤Z+2*m ∧ |(sweep Z 1 1 u).2|≤Z+2*m := by
    have i := splitBound pos _ _ r
    have j := splitBound pos _ _ s
    have h (x : ℤ) := And.intro (Int.emod_nonneg x pos.ne') (Int.emod_lt_of_pos x pos)
    have l := h u.1
    have t := h u.2
    simp only [sweep,one_mul,abs_le] at i j ⊢
    omega
  obtain ⟨r,s⟩ := step _ _ a b
  obtain ⟨i,j⟩ := step 25 (sweep Z 1 1 v) (by omega) (by omega)
  dsimp only
  constructor <;> omega

theorem rawPair {Z x y : ℤ} (p : 1≤Z) (a : |x|≤2*Z) (b : |y|≤2*Z) :
    |x*(x+2*y)-y*(2*x-y)-2|≤12*Z*Z ∧ |y*(2*x-y)|≤12*Z*Z := by
  have i := mul_le_mul a a (abs_nonneg _) (by omega)
  have j := mul_le_mul b b (abs_nonneg _) (by omega)
  have k := mul_le_mul a b (abs_nonneg _) (by omega)
  rw [←abs_mul,abs_le] at i j k
  rw [abs_le,abs_le]
  constructor <;> constructor <;> nlinarith

end LucasQuart

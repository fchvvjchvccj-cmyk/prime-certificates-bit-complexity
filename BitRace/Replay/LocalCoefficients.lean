import BitRace.Replay.LocalFold

/-! Recover the two integer coefficients of the cyclotomic
resultant without forming a Sylvester matrix or its minors. -/
namespace BitRace.LocalNorm.Halve
open Polynomial Finset

noncomputable def init (k : ℕ) (f : ℤ[X]) := rest k ⟨-f,1⟩

noncomputable def read (w : Pair) : ℤ × ℤ := (w.u.eval (-1),w.v.eval (-1))

noncomputable def run (k : ℕ) (f : ℤ[X]) := read (finish k (init k f))

theorem point_read (w : Pair) :
    pointAt w (-1) = point ((read w).1 : ℂ) ((read w).2 : ℂ) := by
  have atOne (P : ℤ[X]) : atC P (-1) = ((P.eval (-1):ℤ):ℂ) := by
    unfold atC reduce
    have e : (-1:ℂ) = (Int.castRingHom ℂ) (-1) := by simp
    rw [e,eval_map,eval₂_at_apply]
    rfl
  rw [pointAt,atOne,atOne]
  rfl

theorem init_correct (k : ℕ) (f : ℤ[X]) :
    total k (init k f) =
    point (((equation (order k) f).coeff 0:ℤ):ℂ) (((equation (order k) f).coeff 1:ℤ):ℂ) := by
  let : NeZero ((order k):ℂ) := ⟨by
    have pos : 0 < order k := by unfold order;positivity
    exact_mod_cast pos.ne'⟩
  obtain ⟨z,h⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (order k)
  let g (x : ℂ) := (reduce ℂ f).eval x
  have eq : values (group k) g = reduce ℂ (equation (order k) f) := (spread f h).symm
  have pair := two_values (group k) g
  rw [eq,reduce,coeff_map,coeff_map] at pair
  rw [init,total_rest]
  refine Eq.trans ?_ pair.symm
  apply prod_congr rfl
  intro x _
  simp only [pointAt,atC,reduce,Polynomial.map_neg,eval_neg,Polynomial.map_one,eval_one,g]

theorem correct (k : ℕ) (f : ℤ[X]) :
    run k f = ((equation (order k) f).coeff 0,(equation (order k) f).coeff 1) := by
  have h := exit k (init k f)
  rw [point_read,init_correct] at h
  apply Prod.ext
  · exact Int.cast_injective (α := ℂ) (congrArg TrivSqZeroExt.fst h)
  · exact Int.cast_injective (α := ℂ) (congrArg TrivSqZeroExt.snd h)

def Good (n k : ℕ) (f : ℤ[X]) :=
  (order k).Coprime n ∧ (n:ℤ) ∣ (run k f).1 ∧ n.Coprime (run k f).2.natAbs

theorem iff_pass (n k : ℕ) (f : ℤ[X]) :
    Good n k f ↔ Pass n (order k) f := by
  rw [Good,correct,Pass,and_iff_right (show 0 < order k by unfold order;positivity)]

theorem force {n k : ℕ} {f : ℤ[X]} (ok : Good n k f) :
    ShortSeeds.Fourth.Common n (order k) := common ((iff_pass _ _ _).mp ok)

end BitRace.LocalNorm.Halve

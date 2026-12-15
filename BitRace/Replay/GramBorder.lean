import BitRace.RelationRace

/-! Bounding squared volumes when a new short row correlates
with at least one previous row. -/
namespace BitRace.Relations.Volume
open Matrix Finset
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

theorem project_le (hp : A.PosDef) (diag : ∀ i, A i i = 3)
    (v u : I → ℝ) (eq : A *ᵥ u = v) (i : I) :
    (v i)^2 ≤ 3 * (v ⬝ᵥ u) := by
  let d := v i / 3
  let w : I → ℝ := Pi.single i d
  have he : w ⬝ᵥ A *ᵥ w = d*(3*d) := by
    unfold w
    rw [single_dotProduct]
    change d*(A i ⬝ᵥ Pi.single i d) = _
    rw [dotProduct_single, diag]
  have hu : u ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ u := hp.isHermitian.isSymm.dotProduct_mulVec_comm
  have cross : w ⬝ᵥ v = d*v i := single_dotProduct _ _ _
  have pos := hp.posSemidef.dotProduct_mulVec_nonneg (u-w)
  simp only [star_trivial,mulVec_sub,sub_dotProduct,dotProduct_sub,hu,he,eq,cross] at pos
  rw [dotProduct_comm v u]
  unfold d at pos
  linarith

theorem border (hp : A.PosDef) (diag : ∀ i, A i i = 3) (v : I → ℝ) :
    let W := fromBlocks A (Matrix.of fun i (_ : Unit) => v i)
      (Matrix.of fun (_ : Unit) j => v j) (Matrix.of fun (_ _ : Unit) => (3 : ℝ))
    W.det ≤ A.det * 3 ∧
    ((∃ i, 1 ≤ (v i)^2) → W.det ≤ A.det * (8/3)) := by
  let : Invertible A := hp.isUnit.invertible
  let u := ⅟A *ᵥ v
  have hu : A *ᵥ u = v := by unfold u;rw [mulVec_mulVec,mul_invOf_self,one_mulVec]
  have ne : 0 ≤ v ⬝ᵥ u := by
    have pos := hp.posSemidef.dotProduct_mulVec_nonneg u
    rwa [star_trivial,hu,dotProduct_comm] at pos
  dsimp only
  rw [det_fromBlocks₁₁,det_unique (n := Unit),Matrix.sub_apply,Matrix.of_apply,Matrix.mul_assoc]
  change A.det * (3 - v ⬝ᵥ u) ≤ _ ∧ (_ → A.det * (3 - v ⬝ᵥ u) ≤ _)
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) hp.det_pos.le
  · rintro ⟨i,hi⟩
    have := project_le hp diag v u hu i
    exact mul_le_mul_of_nonneg_left (by linarith) hp.det_pos.le

end BitRace.Relations.Volume

import BitRace.Replay.GramRows
import BitRace.Replay.GramGrow
import BitRace.Replay.GramLength

/-! The prime-determinant route with three distinct indices cannot
afford one full-width write per vertex. Compressed layouts, higher
arity and other order certificates are outside the obstruction. -/
namespace BitRace.Relations.Volume
open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {E : I → Link I} {n : ℕ}

theorem integer_bound (dist : Distinct E) (pr : (matrix E).det.natAbs.Prime)
    (large : 5 < (matrix E).det.natAbs) :
    ((matrix E).det.natAbs:ℝ)^2 ≤ (14/5:ℝ)^Fintype.card I := by
  let f := Int.castRingHom ℝ
  let B := f.mapMatrix (gram E)
  have det : B.det = ((matrix E).det.natAbs:ℝ)^2 := by
    rw [show B = f.mapMatrix (gram E) from rfl,← RingHom.map_det,det_sq]
    simp [f]
  have nz : B.det ≠ 0 := by rw [det];positivity
  have pos : B.PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (f.mapMatrix (matrix E))
    rw [conjTranspose_eq_transpose_of_trivial] at h
    unfold B gram
    rw [map_mul]
    exact h
  have hp : B.PosDef := pos.posDef_iff_mulVec_injective.mpr
    (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr nz)))
  have entry (i j) : B i j = ((gram E i j):ℝ) := rfl
  have dg (i) : B i i = 3 := by rw [entry,diag_three dist];norm_num
  have step {i j} (h : gram E i j ≠ 0) : 1 ≤ (B i j)^2 := by
    have h' : 1 ≤ (gram E i j)^2 := by
      have t : 0 < (gram E i j)^2 := sq_pos_of_ne_zero h
      omega
    rw [entry]
    exact_mod_cast h'
  rw [← det]
  apply bound hp dg
  intro a
  obtain ⟨b,c,ba,ca,cb,ab,ac⟩ := near_int dist pr large a
  exact ⟨b,c,ba,ca,cb,step ab,ac.imp (fun h => step h) (fun h => step h)⟩

theorem labels (hb : 2048 ≤ n.size) (dist : Distinct E) (pr : (matrix E).det.natAbs.Prime)
    (size : n < ((matrix E).det.natAbs+1)^2) :
    35*n.size < 52*Fintype.card I+105 := by
  have large : 5 < (matrix E).det.natAbs := by
    by_contra! le
    have hi := size.trans_le (Nat.pow_le_pow_left (Nat.add_le_add_right le 1) 2)
    have : n.size ≤ 6 := Nat.size_le.mpr (by omega)
    omega
  exact length hb size (integer_bound dist pr large)

theorem overflow (hb : 2048 ≤ n.size) (dist : Distinct E) (pr : (matrix E).det.natAbs.Prime)
    (size : n < ((matrix E).det.natAbs+1)^2) {t : ℕ} (writes : Fintype.card I*n.size ≤ t) :
    CM.U n.size + 2*n.size < t :=
  (exceeds hb (labels hb dist pr size)).trans_le writes

open BitRace.Dispatch EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep in
theorem clock {K M c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} (J : Job e d M S)
    (hb : 2048 ≤ n.size) (add : c ≤ n.size) (dist : Distinct E)
    (pr : (matrix E).det.natAbs.Prime) (size : n < ((matrix E).det.natAbs+1)^2)
    {z : Bits} (hit : reached K M n z) (writes : Fintype.card I*n.size ≤ J.steps n z) :
    ¬ J.Remaining n c := by
  intro h
  have paid := h z hit
  have tm := overflow hb dist pr size writes
  have := CM.V_le_U n.size
  unfold WordScan.width at paid
  omega

end BitRace.Relations.Volume

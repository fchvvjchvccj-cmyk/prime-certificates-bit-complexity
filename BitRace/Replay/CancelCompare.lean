import BitRace.ProjectiveRace

/-! The final column scan runs two comparisons in parallel:
test equality to y and to y+n, including both final carries. -/
namespace BitRace.PowerClass.Degree.Projective.Cancel
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit
open Shift.Cyclic Shift.Packed.LocalTest Replay
variable {K N t y n : ℕ}

abbrev Compare (K : ℕ) := Carry K × Carry K

def beginTest (K : ℕ) : Compare K :=
  (⟨0,0,0,true⟩,⟨MulDigit.digit K 1,0,0,true⟩)

noncomputable def observe (s : Cell K ≃ Column (span K)) (q : Compare K)
    (col : Column (span K)) :=
  (read s 0 q.1 col,read s 0 q.2 col)

def flag (q : Compare K) := done' q.1 || done' q.2

theorem parallel (s : Cell K ≃ Column (span K)) (xs : List (Column (span K))) (q : Compare K) :
    xs.foldl (observe s) q = (xs.foldl (read s 0) q.1,xs.foldl (read s 0) q.2) := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,ih];rfl

theorem finish (s : Cell K ≃ Column (span K)) (hk : 0<K)
    (ht : t < (2^K)^N) (hy : y < (2^K)^N) (hn : n < (2^K)^N) :
    flag ((strip s N t y n 0).foldl (observe s) (beginTest K))=true ↔
      t=y ∨ t=y+n := by
  have hi : 1 < 2^K := one_lt_pow₀ (by decide) hk.ne'
  rw [flag,parallel,Bool.or_eq_true,tail _ _ _ _ _ _ _ ht hy hn,tail _ _ _ _ _ _ _ ht hy hn]
  simp [beginTest,need,val,MulDigit.digit,Nat.mod_eq_of_lt hi]

end BitRace.PowerClass.Degree.Projective.Cancel

import tools.e3.PowerVote

/-! 进制至少为 256，故可复用旧时钟。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def pick (d : ℕ) (f : Bool) (xs : Rows) := judge f (scan (empty d) (lens xs))

inductive Journey (d : ℕ) : Bool → Rows → Bool → ℕ → Prop
  | stop {f xs y} (h : (pick d f xs).2 = some y) : Journey d f xs y 1
  | next {f xs y j} (h : (pick d f xs).2 = none)
      (rest : Journey d (pick d f xs).1 (down d xs) y j) : Journey d f xs y (j+1)

theorem find_path (m : ℕ) (xs : Rows) (flag : Bool) (nz : xs ≠ [])
    (room : ∀ a ∈ lens xs, a < radix d^(m+1)) :
    ∃ y j, Journey d flag xs y j ∧ 0 < j ∧ j ≤ m+1 ∧
      (y = true ↔ wrong d flag (lens xs)) := by
  induction m generalizing xs flag with
  | _ =>
    have spec :
        match (pick d flag xs).2 with
        | some y => y = true ↔ wrong d flag (lens xs)
        | none => (∃ a ∈ lens xs, radix d ≤ a) ∧
            (wrong d (pick d flag xs).1 (lens (down d xs)) ↔
              wrong d flag (lens xs)) := by
      rw [(info d xs).1]
      cases xs with
      | nil => contradiction
      | cons row ys => exact decision d (weigh row.1) flag (lens ys)
    cases h : (pick d flag xs).2 with
    | some y =>
      rw [h] at spec
      exact ⟨y,1,.stop h,by decide,by omega,spec⟩
    | none =>
      rw [h] at spec
      simp only at spec
      obtain ⟨⟨a,mem,big⟩,iff⟩ := spec
      first
      | have := room a mem
        rw [pow_one] at this
        exact (big.not_gt this).elim
      | rename_i m ih
        have ne : down d xs ≠ [] := by
          cases xs with
          | nil => contradiction
          | cons row ys => obtain ⟨w,v⟩ := row;simp [down]
        have less (k : ℕ) (hk : k ∈ lens (down d xs)) : k < radix d^(m+1) := by
          rw [(info d xs).1] at hk
          obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hk
          rw [Nat.div_lt_iff_lt_mul (positive d),← pow_succ]
          exact room g hg
        obtain ⟨y,j,path,pos,le,eq⟩ := ih _ (pick d flag xs).1 ne less
        exact ⟨y,j+1,.next h path,by omega,by omega,eq.trans iff⟩



theorem clean (d j : ℕ) (xs : Rows) :
    erase (tape ((down d)^[j] xs)) = erase (tape xs) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',(info d _).2,ih]

theorem same_size (d : ℕ) (xs : Rows) :
    (tape (down d xs)).length = (tape xs).length := by
  simpa only [erase,List.length_map] using congrArg List.length (info d xs).2

end BitRace.Replay.Composite.ShapeTest.Power

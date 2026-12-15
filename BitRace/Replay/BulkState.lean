import BitRace.Replay.BulkZip
import BitRace.Replay.BulkFeed

/-! The same marker clocks all lanes. Each individual
projection follows the previously verified three-track program. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep Shift.Cyclic Degree.Projective Replay
variable {K h N L i n y : ℕ} {x : Vector h}
  (e : Code h K) (s : Cell K ≃ Column (span K)) (d : MulDigit.Lane K ≃ Column (MulDigit.width K))

abbrev Sheet (h K : ℕ) := List (Column (width h K))

theorem len {cs : Sheet h K} {m : ℕ} (ok : View e s cs N x y n m) : cs.length=N := by
  have a := congrArg List.length (ok 0)
  rwa [List.length_map,length_strip] at a

def advance := batch e s (Cancel.rule d s)
def enter (h K : ℕ) (_ : ZMod h) := Mont.initial K

def path (cs : Sheet h K) : ℕ → Sheet h K
  | 0 => cs
  | i+1 => (both (advance e s d) (enter h K) (path cs i)).2

theorem simulation {cs : Sheet h K} (ok : View e s cs N x y n (2^(N-L)))
    (odd : Odd n) (xs : ∀ k, x k < (2^K)^N) (space : y+n ≤ (2^K)^N)
    (ns : n < (2^K)^N) (limit : L≤N) (le : i ≤ L) (j : ZMod h) :
    (path e s d cs i).map (view e s j) = Cancel.data s L N n (x j) y i := by
  induction i with
  | zero =>
    simp only [path,Cancel.data,Cancel.value,Nat.add_zero]
    exact ok j
  | succ i ih =>
    have a := (projection e s (Cancel.rule d s) j (enter h K) (path e s d cs i)).2
    rw [ih (by omega)] at a
    exact a.trans (Cancel.each d s odd (xs j) space ns limit le).1

theorem mark_end {cs : Sheet h K} (ok : View e s cs N x y n (2^(N-L)))
    (odd : Odd n) (xs : ∀ k, x k < (2^K)^N) (space : y+n ≤ (2^K)^N)
    (ns : n < (2^K)^N) (limit : L≤N) (lt : i < L) :
    ((both (advance e s d) (enter h K) (path e s d cs i)).1 0).mark=true ↔ i+1=L := by
  have a := (projection e s (Cancel.rule d s) 0 (enter h K) (path e s d cs i)).1
  rw [simulation e s d ok odd xs space ns limit lt.le] at a
  unfold advance
  rw [a]
  exact (Cancel.each d s odd (xs 0) space ns limit lt).2

theorem count (cs : Sheet h K) (i : ℕ) : (path e s d cs i).length = cs.length := by
  induction i with
  | zero => rfl
  | succ j ih => rw [path,both];simp only [Sweep.flip_length,length_walk,ih]

end BitRace.PowerClass.Parallel

import BitRace.Replay.FrameShift

/-! One half-sweep and a fixed renaming of the two stacks put the frame
in the exact orientation required by the Montgomery circuit. -/
namespace BitRace.Frame
open EF.Criterion EF.Criterion.Mont EF.Criterion.Sweep Replay

variable {S : Type}

def swapCmd : Cmd S → Cmd S
  | .halt v => .halt v
  | .read j => .read j
  | .toss j => .toss j
  | .putA v p => .putB v p
  | .getA j => .getB j
  | .putB v p => .putA v p
  | .getB j => .getA j

def mirror (P : S → Cmd S) := fun s => swapCmd (P s)
theorem mirror_twice (P : S → Cmd S) : mirror (mirror P) = P := by
  funext s
  unfold mirror
  cases P s <;> rfl

variable {P : S → Cmd S} {s : S} {u a b : Bits} {tree : Tree}

theorem swapped (h : Runs P s u a b tree) : Runs (mirror P) s u b a tree := by
  induction h with
  | halt h => exact .halt (by rw [mirror,h];rfl)
  | read h _ ih => exact .read (by rw [mirror,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [mirror,h];rfl) ih jh
  | putA h _ ih => exact .putB (by rw [mirror,h];rfl) ih
  | putB h _ ih => exact .putA (by rw [mirror,h];rfl) ih
  | getA h _ ih => exact .getB (by rw [mirror,h];rfl) ih
  | getB h _ ih => exact .getA (by rw [mirror,h];rfl) ih

abbrev Turn (K : ℕ) := PC Bool (wide K)
def identityRule (K : ℕ) : Rule Bool (wide K) := fun v c => (v,c)
def turnCost (K N : ℕ) := 2*(wide K+1)*N+2

theorem turn {K N n x : ℕ} {e : MulDigit.Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    {i : Turn K → S} {exit : S}
    (h : Connected (mirror P) (act (identityRule K)) i)
    (eq : i (.done false) = exit)
    (r : Runs (mirror P) exit u (stack (ready e d N n x) b) a tree) :
    Runs P (i (.enter true false)) u (stack (Sweep.flip (ready e d N n x)) a) b
      (timed (turnCost K N) tree) := by
  let cs := ready e d N n x
  have start : At (nested h u tree) true (Sweep.after true
      (walk (act (identityRule K) true) false (Sweep.flip cs)).1)
      a (stack (Sweep.flip (walk (act (identityRule K) true) false (Sweep.flip cs)).2) b) 0 := by
    rw [walk_back,Sweep.flip_flip]
    change Runs (mirror P) (i (.done false)) u (stack cs b) a tree
    rwa [eq]
  have q := half_trace (R := nested h u tree) (d := true) (q := false)
    (a := a) (b := b) (t := 0) (Sweep.flip cs) start
  rw [flip_length, show cs.length=N from sheet_length _ _ _ _ _ _ _ _ _, Nat.zero_add] at q
  have tr : Runs (mirror P) (i (.enter true false)) u b (stack (Sweep.flip cs) a)
      (timed (turnCost K N) tree) := q
  have sw := swapped tr
  rwa [mirror_twice] at sw

end BitRace.Frame

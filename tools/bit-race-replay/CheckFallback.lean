import BitRace.Replay.FallbackFrame

/-! Concrete interpreter regression for a destructive first read.
This four-case Boolean fixture is not a primality test. -/
namespace FallbackChecks

open BitRace BitRace.Replay BitRace.Replay.Fallback

inductive PC where
  | read | save (bit : Bool) | choose | left | right | stop (bit : Bool)

def jump : Bool → PC
  | false => .left
  | true => .right

def prog : PC → Cmd PC
  | .read => .read fun w => .save (w.getD false)
  | .save b => .putB b .choose
  | .choose => .toss jump
  | .left => .read fun w => .stop (!w.getD true)
  | .right => .getB fun w => .stop (w.getD false)
  | .stop b => .halt b

def afterPrefix (lo hi : Bool) (xs : Bits) : Config PC :=
  ⟨.choose, hi :: xs, [], [lo]⟩

def afterLeft (lo hi : Bool) (xs : Bits) : Config PC :=
  ⟨.stop (!hi), xs, [], [lo]⟩

def afterRight (lo : Bool) (xs : Bits) : Config PC :=
  ⟨.stop lo, xs, [], []⟩

theorem common (lo hi : Bool) (xs : Bits) :
    Walk prog ⟨.read, lo :: hi :: xs, [], []⟩ (afterPrefix lo hi xs) 2 :=
  .cons (d := ⟨.save lo, hi :: xs, [], []⟩) rfl (.cons rfl (.nil _))

theorem testLeft (lo hi : Bool) (xs : Bits) :
    Walk prog {(afterPrefix lo hi xs) with pc := .left} (afterLeft lo hi xs) 1 :=
  .cons rfl (.nil _)

theorem testRight (lo : Bool) (xs : Bits) :
    Walk prog ⟨.right, xs, [], [lo]⟩ (afterRight lo xs) 1 :=
  .cons rfl (.nil _)

/-- The first branch consumed one extra input bit. Rewinding is impossible.
The second test depends only on stack B and still terminates in one step. -/
theorem without_rewind (lo hi : Bool) (xs : Bits) :
    ∃ last, Walk prog {(afterLeft lo hi xs) with pc := .right} last 1 ∧
      last.pc = .stop lo := by
  let m : Mask := ⟨false, false, true⟩
  let inside : PC → Prop := fun s => s = .right ∨ ∃ d, s = .stop d
  have safe : m.region prog inside := by
    intro q mem
    rcases mem with rfl | ⟨d, rfl⟩
    · exact ⟨rfl, fun z => .inr ⟨z.getD false, rfl⟩⟩
    · trivial
  have eq : m.agrees (S := PC) ⟨PC.right, hi :: xs, [], [lo]⟩
      {(afterLeft lo hi xs) with pc := PC.right} := by simp [m, Mask.agrees, afterLeft]
  obtain ⟨last, walk, h⟩ := m.transfer safe (.inl rfl) eq (testRight lo (hi :: xs))
  exact ⟨last, walk, h.1.symm⟩

variable {k : ℕ} (e : Label PC ≃ Fin (k+1))

theorem exec_all (lo hi : Bool) (xs : Bits) (u : ℕ) :
    exec e prog none ⟨.read, lo :: hi :: xs, [], []⟩ [] u =
      if (if hi then 6 else 5) ≤ u then
        some (if hi then (lo, [true]) else (true, [false])) else none := by
  rw [(common lo hi xs).fuel e, inline_first e
    (show prog (afterPrefix lo hi xs).pc = .toss jump from rfl)]
  change (if 2 ≤ u then exec e prog (first PC.right)
    {(afterPrefix lo hi xs) with pc := PC.left} [] (u-2) else none) = _
  rw [(testLeft lo hi xs).fuel e]
  cases hi with
  | false =>
    rw [hit e (show prog (afterLeft lo false xs).pc = .halt true from rfl)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  | true =>
    have resume : ∀ t : ℕ, exec e prog (first PC.right) (afterLeft lo true xs) [] t =
        if 3 ≤ t then some (lo, [true]) else none := by
      intro t
      cases t with
      | zero => rfl
      | succ t =>
        rw [miss e (show prog (afterLeft lo true xs).pc = .halt false from rfl)]
        change exec e prog second ⟨.right, xs, [], [lo]⟩ [true] t = _
        rw [(testRight lo xs).fuel e,
          stop_second e (show prog (afterRight lo xs).pc = .halt lo from rfl)]
        split_ifs <;> first | rfl | omega
    rw [resume]
    simp only [↓reduceIte]
    split_ifs <;> first | rfl | omega

theorem check_run (entry : e (enter none .read) = 0) :
    run k (code e prog) true 5 [] 5 = some (true, [false]) ∧
    run k (code e prog) true 5 [] 4 = none ∧
    run k (code e prog) true 3 [] 6 = some (true, [true]) ∧
    run k (code e prog) true 3 [] 5 = none ∧
    run k (code e prog) true 6 [] 6 = some (false, [true]) := by
  simp only [run_eq_loop, ← entry]
  exact ⟨(exec_all e true false [true] 5).trans rfl,
    (exec_all e true false [true] 4).trans rfl,
    (exec_all e true true [] 6).trans rfl,
    (exec_all e true true [] 5).trans rfl,
    (exec_all e false true [true] 6).trans rfl⟩

#print axioms without_rewind
#print axioms exec_all
#print axioms check_run

end FallbackChecks

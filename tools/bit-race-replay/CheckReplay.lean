import BitRace.Replay.Preparation

/-! Regression checks on the actual BitRace.run interpreter.
The small controller below tests transcript handling only. It is not used
as a primality test, and we make no Valid claim about it. -/

open BitRace BitRace.Replay

namespace ReplayChecks

inductive State where | root | more | yes | no

def K : State → Cmd State
  | .root => .toss fun b => if b then .more else .no
  | .more => .toss fun b => if b then .no else .yes
  | .yes => .halt true
  | .no => .halt false

def T : Tree := .fork (.halt false) (.fork (.halt true) (.halt false))

def fixture : Plan State where
  K := K
  start := .root
  tree := fun _ => T
  runs _ := .toss rfl (.halt rfl) (.toss rfl (.halt rfl) (.halt rfl))

theorem checkWords {k : ℕ} (e : Addr State ≃ Fin (k+1)) (h : e (active .root) = 0)
    (n : ℕ) :
    let M := fixture.machine e
    run k M.gen true n [true, false] 5 = some (true, [true, false]) ∧
    run k M.gen true n [true, false] 4 = none ∧
    run k M.gen true n [false] 3 = some (false, [false]) ∧
    run k M.ver false n [true, false] 4 = some (true, []) ∧
    run k M.ver false n [true, false] 3 = none ∧
    run k M.ver false n [true] 3 = some (false, []) ∧
    run k M.ver false n [true, false, false] 4 = some (false, []) ∧
    run k M.ver false n [] 2 = some (false, []) := by
  have good : [true, false] ∈ (fixture.tree n).leaves := by simp [fixture, T, Tree.leaves]
  have bad : [false] ∈ (fixture.tree n).leaves := by simp [fixture, T, Tree.leaves]
  exact ⟨(fixture.gen_fuel e h n good 5).trans rfl,
    (fixture.gen_fuel e h n good 4).trans rfl,
    (fixture.gen_fuel e h n bad 3).trans rfl,
    (fixture.ver_fuel e h n [true, false] 4).trans rfl,
    (fixture.ver_fuel e h n [true, false] 3).trans rfl,
    (fixture.ver_fuel e h n [true] 3).trans rfl,
    (fixture.ver_fuel e h n [true, false, false] 4).trans rfl,
    (fixture.ver_fuel e h n [] 2).trans rfl⟩

theorem checkEven {S : Type} (P : OddPlan S) {k : ℕ}
    (e : Addr (S ⊕ OddPlan.Extra) ≃ Fin (k+1)) (h : e (active P.plan.start) = 0)
    {n : ℕ} (even : n % 2 = 0) (ne : n ≠ 2) (c : Bits) :
    run k (P.plan.machine e).ver false n c 5 = some (false, []) := by
  obtain ⟨reject, cheap⟩ := P.even_limit even ne c
  exact (P.plan.ver_fuel e h n c 5).trans ((ite_eq_left cheap).trans
    (by change some ((P.wrapped n).accept c, ([] : Bits)) = _; rw [reject]))

#print axioms checkWords
#print axioms checkEven

end ReplayChecks

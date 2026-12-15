import BitRace.Replay.BufferBound

/-! FIFO queue tests on actual BitRace.run, including overflow, truncated
failure output, a complete successful flush, and the d=0 baseline. -/
namespace BufferChecks

open BitRace BitRace.Replay
open BitRace.Replay.Deferred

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

theorem one {k : ℕ} (e : Deferred.Label State 1 ≃ Fin (k+1))
    (entry : e (Deferred.active .root (Deferred.empty 1)) = 0) (n : ℕ) :
    let Q := Deferred.code e K
    run k Q true n [false] 2 = some (false, []) ∧
    run k Q true n [false] 1 = none ∧
    run k Q true n [true,true] 4 = some (false, [true]) ∧
    run k Q true n [true,true] 3 = none ∧
    run k Q true n [true,false] 5 = some (true, [true,false]) ∧
    run k Q true n [true,false] 4 = none := by
  have a : [false] ∈ (fixture.tree n).leaves := by simp [fixture, T, Tree.leaves]
  have b : [true,true] ∈ (fixture.tree n).leaves := by simp [fixture, T, Tree.leaves]
  have c : [true,false] ∈ (fixture.tree n).leaves := by simp [fixture, T, Tree.leaves]
  exact ⟨(fuel fixture e entry n a 2).trans rfl, (fuel fixture e entry n a 1).trans rfl,
    (fuel fixture e entry n b 4).trans rfl, (fuel fixture e entry n b 3).trans rfl,
    (fuel fixture e entry n c 5).trans rfl, (fuel fixture e entry n c 4).trans rfl⟩

theorem zero {k : ℕ} (e : Deferred.Label State 0 ≃ Fin (k+1))
    (entry : e (Deferred.active .root (Deferred.empty 0)) = 0) (n : ℕ) :
    run k (Deferred.code e K) true n [false] 3 = some (false,[false]) := by
  exact (fuel fixture e entry n (z := [false]) (by simp [fixture, T, Tree.leaves]) 3).trans rfl

theorem two {k : ℕ} (e : Deferred.Label State 2 ≃ Fin (k+1))
    (entry : e (Deferred.active .root (Deferred.empty 2)) = 0) (n : ℕ) :
    run k (Deferred.code e K) true n [true,true] 3 = some (false,[]) ∧
    run k (Deferred.code e K) true n [true,false] 5 = some (true,[true,false]) := by
  exact ⟨(fuel fixture e entry n (z := [true,true]) (by simp [fixture, T, Tree.leaves]) 3).trans rfl,
    (fuel fixture e entry n (z := [true,false]) (by simp [fixture, T, Tree.leaves]) 5).trans rfl⟩

#print axioms one
#print axioms zero
#print axioms two

end BufferChecks

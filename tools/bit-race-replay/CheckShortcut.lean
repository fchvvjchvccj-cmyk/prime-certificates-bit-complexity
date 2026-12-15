import BitRace.Replay.VerifierSaving

/-! Synthetic machine tests for the bottom-bit encoding. The first push
is virtual. Popping a bit above it must not consume the virtual one. -/
namespace ShortcutChecks

open BitRace BitRace.StackSaving

def program : Code 8 := fun i =>
  match i.val with
  | 0 => (3, false, fun _ => 1)
  | 1 => (3, true, fun _ => 2)
  | 2 => (4, false, fun x => if x = some true then 3 else 8)
  | 3 => (4, false, fun x => if x = some false then 4 else 8)
  | 4 => (4, false, fun x => if x = none then 5 else 8)
  | 5 => (5, true, fun _ => 6)
  | 6 => (6, false, fun x => if x = some true then 7 else 8)
  | 7 => (0, true, fun _ => 7)
  | _ => (0, false, fun _ => 8)

theorem clock {m : ℕ} (e : Label 8 ≃ Fin (m+1)) (entry : e (pre 0) = 0)
    (mode : Bool) :
    run 8 program mode 0 [] 8 = some (true, []) ∧
    run 8 program mode 0 [] 7 = none ∧
    run m (code e program) mode 0 [] 7 = some (true, []) ∧
    run m (code e program) mode 0 [] 6 = none := by
  have step (t : ℕ) : run m (code e program) mode 0 [] t =
      loop program mode t 1 [] [] [false] [] [] := by
    have he : before program 0 = after program 1 (some false) none := rfl
    rw [run_eq_loop, ← entry, inline_step e program he, post_exact]
    rfl
  rw [step, step]
  cases mode <;> decide

/-- The read of an empty virtual stack must be distinguishable from a zero bit. -/
def emptyPop : Code 2 := fun i =>
  match i.val with
  | 0 => (6, false, fun x => if x = none then 1 else 2)
  | 1 => (0, true, fun _ => 1)
  | _ => (0, false, fun _ => 2)

theorem pop {m : ℕ} (e : Label 2 ≃ Fin (m+1)) (entry : e (pre 0) = 0)
    (mode : Bool) :
    run 2 emptyPop mode 0 [] 2 = some (true, []) ∧
    run m (code e emptyPop) mode 0 [] 1 = some (true, []) := by
  have step : run m (code e emptyPop) mode 0 [] 1 =
      loop emptyPop mode 1 1 [] [] [] [] [] := by
    have he : before emptyPop 0 = after emptyPop 1 none none := rfl
    rw [run_eq_loop, ← entry, inline_step e emptyPop he, post_exact]
    rfl
  rw [step]
  cases mode <;> decide

#print axioms clock
#print axioms pop

end ShortcutChecks

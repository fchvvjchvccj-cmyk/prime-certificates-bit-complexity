import BitRace.Replay.Flat
import BitRace.Replay.Shortcut

namespace BitRace.StackSaving

variable {k m : ℕ} (e : Label k ≃ Fin (m+1)) (Q : Code k)

private def Earlier (t : ℕ) (q : Fin (k+1)) (x y o : Bits) (r : Bool × Bits) :=
  loop (code e Q) true (t-1) (e (pre q)) x y [] [] o = some r ∨
    (loop (code e Q) true t (e (pre q)) x y [] [] o = some r ∧
      (r.1 = true → Flat Q q x))

private theorem carry {t : ℕ} {q q' : Fin (k+1)} {x y o x' y' o' : Bits} {r : Bool × Bits}
    (next : Earlier e Q t q' x' y' o' r)
    (go : ∀ j, loop (code e Q) true (j+1) (e (pre q)) x y [] [] o =
      loop (code e Q) true j (e (pre q')) x' y' [] [] o')
    (lift : Flat Q q' x' → Flat Q q x) :
    Earlier e Q (t+1) q x y o r := by
  rcases next with h | ⟨h, hf⟩
  · left
    cases t with
    | zero => contradiction
    | succ t =>
      rw [Nat.add_sub_cancel, go]
      exact h
  · exact .inr ⟨(go t).trans h, fun ok => lift (hf ok)⟩

private theorem pre_time {t : ℕ} {q : Fin (k+1)} {x y o : Bits} {r : Bool × Bits}
    (h : loop Q true t q x y [] [] o = some r) :
    Earlier e Q t q x y o r := by
  induction t generalizing q x y o with
  | zero => contradiction
  | succ t ih =>
    obtain ⟨op, bit, j, he⟩ : ∃ op bit j, Q q = (op, bit, j) := ⟨_,_,_,rfl⟩
    rw [loop_step, he] at h
    fin_cases op
    · right
      constructor
      · rw [loop_step, at_label, pre, table, before, he]
        exact h
      · intro ok
        apply Flat.halt (by rw [he]; rfl)
        cases y with
        | nil =>
          change some (bit, o.reverse) = some r at h
          rw [← Option.some.inj h] at ok
          rw [he]
          exact ok
        | cons => contradiction
    · apply carry e Q (ih h)
      · intro i
        rw [loop_step, at_label, pre, table, before, he]
        rfl
      · intro tail
        apply Flat.read (by rw [he]; rfl)
        rw [he]
        exact tail
    · cases y with
      | nil => contradiction
      | cons d ds =>
        apply carry e Q (ih h)
        · intro i
          rw [loop_step, at_label, pre, table, before, he]
          rfl
        · intro tail
          apply Flat.coin (by rw [he]; rfl) d
          rw [he]
          exact tail
    · left
      have hh : before Q q = after Q (j none) (some bit) none := by rw [before, he]; rfl
      rw [Nat.add_sub_cancel, inline_step e Q hh, post_exact]
      exact h
    · left
      have hh : before Q q = after Q (j none) none none := by rw [before, he]; rfl
      rw [Nat.add_sub_cancel, inline_step e Q hh, post_exact]
      exact h
    · left
      have hh : before Q q = after Q (j none) none (some bit) := by rw [before, he]; rfl
      rw [Nat.add_sub_cancel, inline_step e Q hh, post_exact]
      exact h
    · left
      have hh : before Q q = after Q (j none) none none := by rw [before, he]; rfl
      rw [Nat.add_sub_cancel, inline_step e Q hh, post_exact]
      exact h
    · apply carry e Q (ih h)
      · intro i
        rw [loop_step, at_label, pre, table, before, he]
        rfl
      · intro tail
        apply Flat.emit (by rw [he]; rfl)
        rw [he]
        exact tail

theorem same_result (entry : e (pre 0) = 0) {n t : ℕ} {z : Bits} {r : Bool × Bits}
    (h : run k Q true n z t = some r) :
    run m (code e Q) true n z t = some r ∧
    (r.1 = true → ¬ Flat Q 0 n.bits → run m (code e Q) true n z (t - 1) = some r) := by
  rw [run_eq_loop] at h
  simp only [run_eq_loop, ← entry]
  rcases pre_time e Q h with early | ⟨same, flat⟩
  · exact ⟨loop_mono early (Nat.sub_le _ _), fun _ _ => early⟩
  · exact ⟨same, fun ok hnf => (hnf (flat ok)).elim⟩

end BitRace.StackSaving

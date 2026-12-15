import BitRace.Replay.Live

namespace BitRace.StackSaving

variable {k m : ℕ} (e : Label k ≃ Fin (m+1)) (Q : Code k)

private def EarlyV (t : ℕ) (q : Fin (k+1)) (x y o : Bits) (r : Bool × Bits) :=
  loop (code e Q) false (t-1) (e (pre q)) x y [] [] o = some r ∨
    (loop (code e Q) false t (e (pre q)) x y [] [] o = some r ∧
      ∀ closed : Bool, (closed = true → y = []) → Live Q q x closed (t-1))

private theorem carryV {t : ℕ} {q q' : Fin (k+1)} {x y o x' y' o' : Bits} {r : Bool × Bits}
    (next : EarlyV e Q t q' x' y' o' r)
    (go : ∀ j, loop (code e Q) false (j+1) (e (pre q)) x y [] [] o =
      loop (code e Q) false j (e (pre q')) x' y' [] [] o')
    (lift : ∀ i, (∀ c : Bool, (c = true → y' = []) → Live Q q' x' c i) →
      ∀ c : Bool, (c = true → y = []) → Live Q q x c (i+1)) :
    EarlyV e Q (t+1) q x y o r := by
  cases t with
  | zero => simp [EarlyV] at next
  | succ t =>
    rcases next with h | ⟨h, hf⟩
    · exact .inl ((go t).trans h)
    · exact .inr ⟨(go _).trans h, lift t hf⟩

private theorem verifier_pre {t : ℕ} {q : Fin (k+1)} {x y o : Bits} {r : Bool × Bits}
    (h : loop Q false t q x y [] [] o = some r) :
    EarlyV e Q t q x y o r := by
  induction t generalizing q x y o with
  | zero => contradiction
  | succ t ih =>
    obtain ⟨op, bit, j, he⟩ : ∃ op bit j, Q q = (op, bit, j) := ⟨_,_,_,rfl⟩
    rw [loop_step, he] at h
    fin_cases op
    · cases t with
      | zero =>
        right
        constructor
        · rw [loop_step, at_label, pre, table, before, he]; exact h
        · exact fun _ _ => .zero
      | succ t =>
        left
        rw [Nat.add_sub_cancel, loop_step, at_label, pre, table, before, he]
        exact h
    · apply carryV e Q (ih h)
      · intro i
        rw [loop_step, at_label, pre, table, before, he]
        rfl
      · intro i next c hc
        apply Live.read (by rw [he]; rfl)
        rw [he]
        exact next c hc
    · cases y with
      | nil =>
        apply carryV e Q (ih h)
        · intro i
          rw [loop_step, at_label, pre, table, before, he]
          rfl
        · intro i next c hc
          apply Live.eof (by rw [he]; rfl)
          rw [he]
          exact next true (fun _ => rfl)
      | cons d ds =>
        apply carryV e Q (ih h)
        · intro i
          rw [loop_step, at_label, pre, table, before, he]
          rfl
        · intro i next c hc
          cases c with
          | true => exact (List.cons_ne_nil _ _ (hc rfl)).elim
          | false =>
            apply Live.bit (by rw [he]; rfl) d
            rw [he]
            exact next false (by simp)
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
    · apply carryV e Q (ih h)
      · intro i
        rw [loop_step, at_label, pre, table, before, he]
        rfl
      · intro i next c hc
        apply Live.emit (by rw [he]; rfl)
        rw [he]
        exact next c hc

theorem same_verdict (entry : e (pre 0) = 0) {n t : ℕ} {c : Bits} {r : Bool × Bits}
    (h : run k Q false n c t = some r) :
    run m (code e Q) false n c t = some r ∧
      (run m (code e Q) false n c (t-1) = some r ∨ Live Q 0 n.bits false (t-1)) := by
  rw [run_eq_loop] at h
  simp only [run_eq_loop, ← entry]
  rcases verifier_pre e Q h with early | ⟨same, live⟩
  · exact ⟨loop_mono early (Nat.sub_le _ _), .inl early⟩
  · exact ⟨same, .inr (live false (by simp))⟩

end BitRace.StackSaving

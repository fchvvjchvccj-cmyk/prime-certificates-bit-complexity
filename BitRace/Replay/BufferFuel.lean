import BitRace.Replay.Buffer
import BitRace.Replay.Pair

/-! Exact G clocks for the deferred writer. Private buffer state never
becomes an extra work tape. -/
namespace BitRace.Replay.Deferred

variable {S : Type} {d k : ℕ} {K : S → Cmd S} (e : Label S d ≃ Fin (k+1))
  {x a b : Bits} {s : S} {t : Tree}

theorem flush_fuel (w : Buffer d) (label : Label S d) (h : raw K label = flush w)
    (x a b o : Bits) (u : ℕ) :
    loop (code e K) true u (e label) x [] a b o =
      if 1 + w.val.length ≤ u then some (true, o.reverse ++ w.val) else none := by
  rcases w with ⟨xs, cap⟩
  induction xs generalizing label o u with
  | nil =>
    cases u with
    | zero => rfl
    | succ u =>
      rw [loop_step, at_label, h, flush]
      simp
  | cons v vs ih =>
    have small : vs.length ≤ d := (Nat.le_succ _).trans cap
    cases u with
    | zero => rfl
    | succ u =>
      rw [loop_step, at_label, h, flush]
      change loop (code e K) true u (e (finalState ⟨vs, small⟩)) x [] a b (v :: o) = _
      simpa [← Nat.add_assoc] using ih (cap := small) (label := finalState ⟨vs, small⟩) (o := v :: o) (u := u) rfl

private theorem advance (w : Buffer d) (bit : Bool) (z : Bits)
    (tail : ∀ (w' : Buffer d) (o' : Bits) (u : ℕ),
      loop (code e K) true u (e (active s w')) x z a b o' =
        if t.time z + (record d (t.accept z) (w'.val ++ z)).length ≤ u then
          some (t.accept z, o'.reverse ++ record d (t.accept z) (w'.val ++ z)) else none)
    (o : Bits) (u : ℕ) :
    loop (code e K) true u (e (next s (push w bit))) x z a b o =
      if t.time z + (record d (t.accept z) (w.val ++ bit :: z)).length ≤ u then
        some (t.accept z, o.reverse ++ record d (t.accept z) (w.val ++ bit :: z)) else none := by
  rw [push_law w bit (t.accept z) z]
  generalize he : push w bit = p
  rcases p with ⟨_ | v, w'⟩
  · exact tail w' o u
  · cases u with
    | zero => simp
    | succ u =>
      change loop (code e K) true (u+1) (e (emit v s w')) x z a b o = _
      rw [loop_step, at_label, emit, raw]
      change loop (code e K) true u (e (active s w')) x z a b (v :: o) = _
      simpa [← Nat.add_assoc] using tail w' (v :: o) u

/-- A successful leaf is unmodified. A failed leaf only writes the prefix
that did not fit in the d-bit queue. -/
theorem simulate (h : Runs K s x a b t) {z : Bits} (hz : z ∈ t.leaves)
    (w : Buffer d) (o : Bits) (u : ℕ) :
    loop (code e K) true u (e (active s w)) x z a b o =
      if t.time z + (record d (t.accept z) (w.val ++ z)).length ≤ u then
        some (t.accept z, o.reverse ++ record d (t.accept z) (w.val ++ z)) else none := by
  induction h generalizing z w o u with
  | @halt s x a b ok h =>
    simp only [Tree.leaves, Finset.mem_singleton] at hz
    subst z
    cases ok with
    | true =>
      have op : raw (d := d) K (active s w) = flush w := by rw [active, raw, h]; rfl
      simpa [Tree.time, Tree.accept, record] using flush_fuel e w (active s w) op x a b o u
    | false =>
      have under := w.property
      cases u with
      | zero => simp [Tree.time]
      | succ u =>
        rw [loop_step, at_label, active, raw, h]
        simp [Tree.time, Tree.accept, record, Nat.sub_eq_zero_of_le under]
  | read h _ ih | putA h _ ih | getA h _ ih | putB h _ ih | getB h _ ih =>
    cases u with
    | zero => rw [loop_zero, ite_eq_right (by simp [Tree.time])]
    | succ u =>
      rw [loop_step, at_label, active, raw, h]
      simp only [Tree.time, Tree.accept, Nat.succ_add, Nat.succ_le_succ_iff]
      exact ih hz w o u
  | @toss s x a b j l r h _ _ ihl ihr =>
    cases z with
    | nil => exact (Tree.nil_not_mem _ _ hz).elim
    | cons bit z =>
      cases u with
      | zero =>
        rw [loop_zero, ite_eq_right (by have := (l.fork r).time_pos (bit :: z); omega)]
      | succ u =>
        rw [loop_step, at_label, active, raw, h]
        change loop (code e K) true u (e (next (j bit) (push w bit))) x z a b o = _
        cases bit
        · simp only [Tree.time, Tree.accept, Nat.succ_add, Nat.succ_le_succ_iff]
          exact advance e (t := l) w false z (ihl (Tree.left_mem.mp hz)) o u
        · simp only [Tree.time, Tree.accept, Nat.succ_add, Nat.succ_le_succ_iff]
          exact advance e (t := r) w true z (ihr (Tree.right_mem.mp hz)) o u

end BitRace.Replay.Deferred

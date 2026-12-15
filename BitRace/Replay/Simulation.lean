import BitRace.Replay.Core
import Conjectures.PrimeCertificates.FasterUniformBitRace.FirstHalt

/-! Exact fuel laws for the compiled programs, including early failure and
adversarial verifier inputs. -/

namespace BitRace.Replay

variable {S : Type} {K : S → Cmd S} {q : S} {x a b : Bits} {t : Tree}
  {k : ℕ} (e : Addr S ≃ Fin (k+1))

/-- At every fuel amount the generator either has not halted or returns
the label and the choice word in its original order. -/
theorem Runs.gen (h : Runs K q x a b t) {z : Bits} (hz : z ∈ t.leaves)
    (o : Bits) (u : ℕ) :
    loop (compile e K true) true u (e (active q)) x z a b o =
      if t.time z + z.length ≤ u then some (t.accept z, o.reverse ++ z) else none := by
  induction h generalizing z o u with
  | halt h =>
    simp only [Tree.leaves, Finset.mem_singleton] at hz
    subst z
    cases u with
    | zero => simp [Tree.time]
    | succ u =>
      rw [loop_step, compile_at, active, instruction, h, ite_eq_left (by simp [Tree.time])]
      simp [Tree.accept]
  | read h _ ih | putA h _ ih | getA h _ ih | putB h _ ih | getB h _ ih =>
    cases u with
    | zero =>
      rw [loop_zero, ite_eq_right (by simp [Tree.time])]
    | succ u =>
      rw [loop_step, compile_at, active, instruction, h]
      simp only [Tree.time, Tree.accept, Nat.succ_add, Nat.succ_le_succ_iff]
      exact ih hz o u
  | @toss s x a b j l r h _ _ ihl ihr =>
    cases z with
    | nil => exact (Tree.nil_not_mem _ _ hz).elim
    | cons bit z =>
      have cost : (l.fork r).time (bit :: z) + (bit :: z).length =
          (if bit then r.time z else l.time z) + z.length + 2 := by
        cases bit <;> simp [Tree.time] <;> omega
      rw [cost]
      cases u with
      | zero => simp
      | succ u =>
        rw [loop_step, compile_at, active, instruction, h]
        change loop (compile e K true) true u (e (emit bit (j bit))) x z a b o = _
        cases u with
        | zero => simp
        | succ u =>
          rw [loop_step, compile_at, emit, instruction]
          change loop (compile e K true) true u (e (active (j bit))) x z a b (bit :: o) = _
          cases bit
          · simpa [Tree.accept] using ihl (Tree.left_mem.mp hz) (false :: o) u
          · simpa [Tree.accept] using ihr (Tree.right_mem.mp hz) (true :: o) u

/-- The verifier checks the end marker on a completed word. On truncation
it goes straight from the missing read to a rejecting halt. -/
theorem Runs.ver (h : Runs K q x a b t) (c : Bits) (u : ℕ) :
    loop (compile e K false) false u (e (active q)) x c a b [] =
      if t.time c + 1 ≤ u then some (t.accept c, []) else none := by
  induction h generalizing c u with
  | @halt s x a b ok h =>
    cases u with
    | zero => simp
    | succ u =>
      rw [loop_step, compile_at, active, instruction, h]
      change loop (compile e K false) false u
        (e (finish (ok && c.head?.isNone))) x c.tail a b [] = _
      cases u with
      | zero => simp [Tree.time]
      | succ u =>
        rw [loop_step, compile_at, finish, instruction, ite_eq_left (by simp [Tree.time])]
        cases c <;> rfl
  | read h _ ih | putA h _ ih | getA h _ ih | putB h _ ih | getB h _ ih =>
    cases u with
    | zero => simp
    | succ u =>
      rw [loop_step, compile_at, active, instruction, h]
      simp only [Tree.time, Tree.accept, Nat.succ_le_succ_iff]
      exact ih c u
  | @toss s x a b j l r h _ _ ihl ihr =>
    cases u with
    | zero => simp
    | succ u =>
      rw [loop_step, compile_at, active, instruction, h]
      cases c with
      | nil =>
        change loop (compile e K false) false u (e (finish false)) x [] a b [] = _
        cases u with
        | zero => simp [Tree.time]
        | succ u =>
          rw [loop_step, compile_at, finish, instruction, ite_eq_left (by simp [Tree.time])]
          rfl
      | cons bit c =>
        cases bit
        · simp only [Tree.time, Tree.accept, Nat.succ_le_succ_iff]
          exact ihl c u
        · simp only [Tree.time, Tree.accept, Nat.succ_le_succ_iff]
          exact ihr c u

end BitRace.Replay

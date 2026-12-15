import BitRace.Replay.FallbackCode

/-! Exact running time for all fuel amounts, including failed first tests. -/
namespace BitRace.Replay.Fallback.Scheme

variable {S : Type} {k : ℕ} (D : Scheme S) (e : Label S ≃ Fin (k+1))

def cost (n : ℕ) := D.A n + D.L n + (if D.left n then 0 else D.W n) + 2

def output (n : ℕ) : Bool × Bits := (D.left n || D.right n, [!D.left n])

theorem cost_pos (n : ℕ) : 0 < D.cost n := by unfold cost; omega

private theorem miss_fuel (n : ℕ) (fail : D.left n = false) (u : ℕ) :
    exec e D.K (first (D.jump n true)) (D.leftEnd n) [] u =
      if D.W n + 2 ≤ u then some (D.right n, [true]) else none := by
  cases u with
  | zero => simp [exec]
  | succ u =>
    rw [miss e ((D.firstHalt n).trans (congrArg Cmd.halt fail)),
      (D.resume n fail).fuel e, stop_second e (D.resumeHalt n fail)]
    split_ifs <;> first | rfl | omega

/-- Unlike the old sampler, a miss changes branch without a new random
word and without paying for the shared prefix again. -/
theorem fuel (entry : e (enter none D.q) = 0) (n u : ℕ) :
    run k (code e D.K) true n [] u =
      if D.cost n ≤ u then some (D.output n) else none := by
  rw [run_eq_loop, ← entry]
  change exec e D.K none (initial D.q n) [] u = _
  rw [(D.prefixRun n).fuel e, inline_first e (D.branch n), (D.firstRun n).fuel e]
  cases h : D.left n with
  | false =>
    rw [D.miss_fuel e n h]
    simp only [cost, output, h, Bool.false_or, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte]
    split_ifs <;> first | rfl | omega
  | true =>
    rw [hit e ((D.firstHalt n).trans (congrArg Cmd.halt h))]
    simp only [cost, output, h, Bool.true_or, Bool.not_true, ↓reduceIte]
    split_ifs <;> first | rfl | omega

end BitRace.Replay.Fallback.Scheme

import BitRace.Replay.Pumping

/-! A successful path without work-stack instructions induces a finite-state
acceptance language. The random tape can be existentially guessed: D and
Kraft completeness ensure every halting word belongs to the declared set. -/
namespace BitRace.StackSaving

variable {k : ℕ} {Q : Code k}

inductive Flat (Q : Code k) : Fin (k+1) → Bits → Prop where
  | halt {pc x} (op : (Q pc).1 = 0) (ok : (Q pc).2.1 = true) : Flat Q pc x
  | read {pc x} (op : (Q pc).1 = 1)
      (next : Flat Q ((Q pc).2.2 x.head?) x.tail) : Flat Q pc x
  | coin {pc x} (op : (Q pc).1 = 2) (d : Bool)
      (next : Flat Q ((Q pc).2.2 (some d)) x) : Flat Q pc x
  | emit {pc x} (op : (Q pc).1 = 7)
      (next : Flat Q ((Q pc).2.2 none) x) : Flat Q pc x

theorem Flat.realize {pc : Fin (k+1)} {x : Bits} (h : Flat Q pc x) (o : Bits) :
    ∃ (z : Bits) (u : ℕ) (w : Bits), loop Q true u pc x z [] [] o = some (true, w) := by
  induction h generalizing o with
  | halt op ok =>
    exact ⟨[], 1, o.reverse, by rw [loop_step]; dsimp only; rw [op, ok]; rfl⟩
  | read op _ ih =>
    obtain ⟨z, u, w, eq⟩ := ih o
    exact ⟨z, u+1, w, by rw [loop_step]; dsimp only; rw [op]; exact eq⟩
  | coin op d _ ih =>
    obtain ⟨z, u, w, eq⟩ := ih o
    exact ⟨d :: z, u+1, w, by rw [loop_step]; dsimp only; rw [op]; exact eq⟩
  | @emit pc x op _ ih =>
    obtain ⟨z, u, w, eq⟩ := ih ((Q pc).2.1 :: o)
    exact ⟨z, u+1, w, by rw [loop_step]; dsimp only; rw [op]; exact eq⟩

theorem Flat.step (pc : Fin (k+1)) (d : Bool) (u : Bits) (h : Flat Q pc (d :: u)) :
    ∃ q, Flat Q q u ∧ ∀ y, Flat Q q y → Flat Q pc (d :: y) := by
  generalize hx : d :: u = w at h
  induction h with
  | @halt pc x op ok => exact ⟨pc, .halt op ok, fun _ _ => .halt op ok⟩
  | @read pc x op child =>
    subst x
    exact ⟨_, child, fun _ tail => .read op tail⟩
  | coin op bit _ ih =>
    obtain ⟨q, tail, lift⟩ := ih hx
    exact ⟨q, tail, fun y h => .coin op bit (lift y h)⟩
  | emit op _ ih =>
    obtain ⟨q, tail, lift⟩ := ih hx
    exact ⟨q, tail, fun y h => .emit op (lift y h)⟩

theorem flat_implies_prime (P : EF.Candidate) {n : ℕ} (h : Flat P.M.gen 0 n.bits) :
    n.Prime := by
  obtain ⟨z, u, w, eq⟩ := h.realize []
  have hr : run P.M.k P.M.gen true n z u = some (true, w) := by
    rw [run_eq_loop]
    exact eq
  have mem := Replay.halting_mem P.generator hr
  have ok := run_unique ((P.generator n).2.2.1 z mem).1 hr
  exact prime_of_success P.generator P.verifier (z := z)
    (Finset.mem_filter.mpr ⟨mem, by rw [ok]⟩)

def cutoff (k : ℕ) := max 3 (k+2)

/-- In a correct generator with k+1 states, an accepting path on a prime
of more than k+1 bits must touch a work stack (for at least three bits). -/
theorem no_flat (P : EF.Candidate) {n : ℕ} (large : cutoff P.M.k ≤ n.size) :
    ¬ Flat P.M.gen 0 n.bits := by
  intro h
  have hp := flat_implies_prime P h
  obtain ⟨m, lt, hd, run⟩ := pump (Flat P.M.gen) Flat.step hp
    (by rw [Fintype.card_fin]; exact large) h
  have hm := flat_implies_prime P (n := m) run
  exact (hm.eq_one_or_self_of_dvd _ hd).elim hp.ne_one lt.ne

end BitRace.StackSaving

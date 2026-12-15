import BitRace.Replay.Credit

/-! Local verification conditions for a fixed replay core.

A natural-number ranking gives termination and the worst-case time. A rational
potential gives a lower bound on the success reward less the full attempt cost.
Neither function is evaluated by the machine. -/
namespace BitRace.Replay

structure Config (S : Type) where
  pc : S
  x : Bits
  a : Bits
  b : Bits

inductive Move (S : Type) where
  | done (flag : Bool)
  | step (d : Config S)
  | fork (l r : Config S)

variable {S : Type}

def move (K : S → Cmd S) (c : Config S) : Move S :=
  match K c.pc with
  | .halt ok => .done ok
  | .read j => .step ⟨j c.x.head?, c.x.tail, c.a, c.b⟩
  | .toss j => .fork { c with pc := j false } { c with pc := j true }
  | .putA w q => .step { c with pc := q, a := w :: c.a }
  | .getA j => .step { c with pc := j c.a.head?, a := c.a.tail }
  | .putB w q => .step { c with pc := q, b := w :: c.b }
  | .getB j => .step { c with pc := j c.b.head?, b := c.b.tail }

def Config.run (c : Config S) (K : S → Cmd S) (t : Tree) :=
  Runs K c.pc c.x c.a c.b t

private def Move.unfolds (K : S → Cmd S) (t : Tree) : Move S → Prop
  | .done ok => t = .halt ok
  | .step d => ∃ u, d.run K u ∧ t = .tick u
  | .fork l r => ∃ u v, l.run K u ∧ r.run K v ∧ t = .fork u v

private theorem run_of_move {K : S → Cmd S} {c : Config S} {t : Tree}
    (h : (move K c).unfolds K t) : c.run K t := by
  cases he : K c.pc <;> simp only [move, he, Move.unfolds] at h
  · subst t; exact .halt he
  · obtain ⟨_, hx, rfl⟩ := h; exact .read he hx
  · obtain ⟨_, _, hl, hr, rfl⟩ := h; exact .toss he hl hr
  · obtain ⟨_, hx, rfl⟩ := h; exact .putA he hx
  · obtain ⟨_, hx, rfl⟩ := h; exact .getA he hx
  · obtain ⟨_, hx, rfl⟩ := h; exact .putB he hx
  · obtain ⟨_, hx, rfl⟩ := h; exact .getB he hx

/-- Proof annotations on a configuration and its already consumed prefix. -/
structure Account (S : Type) where
  inv : Config S → Bits → Prop
  fuel : Config S → Bits → ℕ
  gain : Config S → Bits → ℚ

namespace Account

variable (A : Account S)

/-- Check both branches for time, but average their remaining credit. -/
def Rules (K : S → Cmd S) (reward : ℚ) (good : Bits → Prop) : Prop :=
  ∀ c w, A.inv c w →
    match move K c with
    | .done ok =>
      1 ≤ A.fuel c w ∧ A.gain c w ≤ (if ok then reward else 0) - 1 ∧
        (ok = true → good w)
    | .step d =>
      A.inv d w ∧ A.fuel d w + 1 ≤ A.fuel c w ∧ A.gain c w + 1 ≤ A.gain d w
    | .fork l r =>
      let u := w ++ [false]
      let v := w ++ [true]
      A.inv l u ∧ A.inv r v ∧
      max (A.fuel l u) (A.fuel r v) + 1 ≤ A.fuel c w ∧
      2 * (A.gain c w + 2) ≤ A.gain l u + A.gain r v

/-- One induction supplies a finite complete tree, its peak, its expected
surplus and the safety of every successful transcript. -/
theorem realize {K : S → Cmd S} {reward : ℚ} {good : Bits → Prop}
    (rules : A.Rules K reward good) (c : Config S) (w : Bits) (start : A.inv c w) :
    ∃ t : Tree, c.run K t ∧ t.peak ≤ A.fuel c w ∧ A.gain c w ≤ Tree.credit reward t ∧
      ∀ z, t.accept z = true → good (w ++ z) := by
  generalize hn : A.fuel c w = n
  induction n using Nat.strong_induction_on generalizing c w with
  | ind n ih =>
    have h := rules c w start
    cases hm : move K c <;> rw [hm] at h
    case done flag =>
      obtain ⟨le, gain, sound⟩ := h
      refine ⟨.halt flag, run_of_move (by rw [hm]; rfl), le.trans_eq hn, gain, ?_⟩
      intro z hz
      cases z with
      | nil => simpa using sound (by simpa [Tree.accept] using hz)
      | cons => simp [Tree.accept] at hz
    case step d =>
      obtain ⟨inv, le, gain⟩ := h
      obtain ⟨t, ht, bound, net, safe⟩ := ih (A.fuel d w) (by omega) d w inv rfl
      refine ⟨.tick t, run_of_move (by rw [hm]; exact ⟨t, ht, rfl⟩),
        (Nat.succ_le_succ bound).trans (le.trans_eq hn), ?_, ?_⟩
      · rw [Tree.credit]
        linarith only [net, gain]
      · exact fun z hz => safe z hz
    case fork l r =>
      obtain ⟨il, ir, le, gain⟩ := h
      obtain ⟨u, hu, pl, gl, sl⟩ := ih (A.fuel l (w ++ [false])) (by omega)
        l (w ++ [false]) il rfl
      obtain ⟨v, hv, pr, gr, sr⟩ := ih (A.fuel r (w ++ [true])) (by omega)
        r (w ++ [true]) ir rfl
      refine ⟨.fork u v, run_of_move (by rw [hm]; exact ⟨u, v, hu, hv, rfl⟩), ?_, ?_, ?_⟩
      · rw [Tree.peak]; omega
      · rw [Tree.credit]; linarith only [gl, gr, gain]
      · intro z hz
        cases z with
        | nil => contradiction
        | cons d z =>
          cases d
          · simpa using sl z hz
          · simpa using sr z hz

end Account

theorem Tree.success_of_credit {t : Tree} {reward : ℚ} (h : 0 < Tree.credit reward t) :
    ∃ z, t.accept z = true := by
  by_contra! none
  have empty : t.good = ∅ := by
    ext z
    simp [Tree.good, none z]
  rw [Tree.credit_exact, Tree.mass, empty, Finset.sum_empty, mul_zero] at h
  have hn : 0 ≤ t.leaves.sum (fun z => weight z * (t.cost z : ℚ)) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (EF.weight_pos z).le (Nat.cast_nonneg _)
  linarith

def initial (q : S) (n : ℕ) : Config S := ⟨q, n.bits, [], []⟩

/-- For large inputs the budget for the certificate length follows from E.
Below the speed threshold the reward is unrestricted. It is only used to
derive existence of a successful choice, not a small-input speed guarantee. -/
theorem frozen_of_rules [Fintype S] (K : S → Cmd S) (q : S)
    (A : ℕ → Account S) (reward : ℕ → ℚ) (m : ℕ)
    (start : ∀ n, (A n).inv (initial q n) [])
    (rules : ∀ n, (A n).Rules K (reward n) (fun w =>
      n.Prime ∧ 0 < w.length ∧ (n.size < m → w.length ≤ budget n.size)))
    (positive : ∀ n : ℕ, n.Prime → 0 < (A n).gain (initial q n) [])
    (fast : ∀ n : ℕ, m ≤ n.size →
      (A n).fuel (initial q n) [] + 1 < CM.V n.size ∧ reward n = CM.U n.size) :
    D3.Frozen := by
  choose T ht using fun n => (A n).realize (rules n) _ _ (start n)
  let P : Plan S := ⟨K, q, T, fun n => (ht n).1⟩
  have valid : Valid T := by
    constructor
    · exact fun n hp => Tree.success_of_credit ((positive n hp).trans_le (ht n).2.2.1)
    · intro n z h
      obtain ⟨hp, pos, short⟩ := (ht n).2.2.2 z h
      refine ⟨hp, pos, ?_⟩
      by_cases small : n.size < m
      · exact short small
      have cap : CM.V n.size ≤ budget n.size := by
        by_cases hb : 65 ≤ n.size
        · apply ((CM.V_le_U n.size).trans (CM.U_le_square hb)).trans
          unfold budget
          nlinarith
        rw [CM.V_small (by omega : n.size ≤ 64)]
        exact Nat.zero_le _
      have hz := Tree.accepted_leaf h
      exact (Tree.leaf_length hz).le.trans (((T n).peak_spec.1 z hz).trans
        ((ht n).2.1.trans ((Nat.le_of_succ_le (fast n (by omega)).1.le).trans cap)))
  apply frozen_of_local P valid (b₀ := m)
  intro b hb n hs
  subst b
  obtain ⟨bound, eq⟩ := fast n hb
  exact ⟨lt_of_le_of_lt (Nat.succ_le_succ (ht n).2.1) bound, fun hp => by
    rw [← eq]
    exact (positive n hp).trans_le (ht n).2.2.1⟩

end BitRace.Replay

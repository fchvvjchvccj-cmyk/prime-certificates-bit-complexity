import BitRace.Replay.Guard
import BitRace.Replay.Local
import BitRace.Replay.Timing

/-! Savings for E0a, E0b and E0c. Statements below use the verified replay
compiler. They do not assert analogous shortcuts for arbitrary machines. -/

namespace BitRace.Replay

/-- There is no need to cost integer reads and stack operations separately.
Each of those instructions is a tick and costs exactly one. -/
def Tree.ticks : Tree → Bits → ℕ
  | .halt _, _ | .fork _ _, [] => 0
  | .tick t, z => t.ticks z + 1
  | .fork l _, false :: z => l.ticks z
  | .fork _ r, true :: z => r.ticks z

theorem Tree.time_ticks {t : Tree} {z : Bits} (hz : z ∈ t.leaves) :
    t.time z = t.ticks z + z.length + 1 := by
  induction t generalizing z with
  | halt =>
    simp [leaves] at hz
    subst z
    rfl
  | tick _ ih =>
    rw [time, ticks, ih hz]
    omega
  | fork l r ihl ihr =>
    cases z with
    | nil => exact (nil_not_mem _ _ hz).elim
    | cons d z =>
      cases d
      · rw [time, ticks, List.length_cons, ihl (left_mem.mp hz)]
        omega
      · rw [time, ticks, List.length_cons, ihr (right_mem.mp hz)]
        omega

theorem instruction_count {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    {n : ℕ} {z : Bits} (hz : z ∈ (P.tree n).leaves) :
    (P.machine e).v n z = (P.tree n).ticks z + z.length + 2 ∧
    (P.machine e).g n z = (P.tree n).ticks z + 2 * z.length + 1 := by
  change (P.tree n).time z + 1 = _ ∧ (P.tree n).time z + z.length = _
  rw [Tree.time_ticks hz]
  omega

/-- Soundness can be transferred without executing the reference algorithm.
Only the forward implication from success to the old criterion is needed. -/
theorem sound_from_reference {n : ℕ} {accepted : Prop}
    (h : accepted → UniformPair.Test n) : accepted → n.Prime :=
  fun ha => (UniformPair.test_iff n).mp (h ha)

private theorem V_ge_six {b : ℕ} (h : 65 ≤ b) : 6 ≤ CM.V b := by
  have small : CM.V 65 = 2145 := by
    rw [CM.V_step (by decide : 64 < 65), CM.V_small (by decide : CM.q 65 ≤ 64)]
    norm_num [CM.q]
  have := CM.V_mono h
  omega

/-- E0c can be proved just by bounding rejected odd inputs. The +2 counts
the initial low-bit read and the final certificate check. -/
theorem OddPlan.verify_odd {S : Type} (P : OddPlan S) {b : ℕ} (hb : 65 ≤ b)
    (reject : ∀ n : ℕ, n.size = b → n % 2 = 1 → ∀ c : Bits, c.length ≤ budget b →
      (P.tree n).accept c = false → (P.tree n).time c + 2 < CM.V b) :
    VerifyAll P.wrapped b := by
  intro n hs
  apply ((P.wrapped n).rejection_complete hb).mp
  intro c hc ha
  by_cases ho : n % 2 = 1
  · rw [wrapped, ite_eq_left ho] at ha ⊢
    exact reject n hs ho c hc ha
  · have ne : n ≠ 2 := by
      intro eq
      have h₂ : Nat.size 2 ≤ 2 := Nat.size_le.mpr (by decide)
      rw [← eq] at h₂
      omega
    have cost := (P.even_limit (by omega : n % 2 = 0) ne c).2
    exact lt_of_le_of_lt cost (V_ge_six hb)

/-- A reduced handoff. For large odd inputs F supplies completeness, E
supplies the length bound, and soundness is needed only on actual successes.
D still covers all small inputs and arbitrary malformed certificates. -/
theorem OddPlan.frozen {S : Type} [Fintype S] (P : OddPlan S) {m : ℕ} (hm : 65 ≤ m)
    (safe : ∀ n : ℕ, n % 2 = 1 → ∀ z, (P.tree n).accept z = true →
      n.Prime ∧ 0 < z.length ∧ (n.size < m → z.length ≤ budget n.size))
    (small : ∀ n : ℕ, n % 2 = 1 → n.size < m → n.Prime → ∃ z, (P.tree n).accept z = true)
    (reject : ∀ n : ℕ, n % 2 = 1 → m ≤ n.size → ∀ c : Bits, c.length ≤ budget n.size →
      (P.tree n).accept c = false → (P.tree n).time c + 2 < CM.V n.size)
    (profit : ∀ p : ℕ, p % 2 = 1 → m ≤ p.size → p.Prime →
      1 < Tree.credit (CM.U p.size) (P.tree p)) : D3.Frozen := by
  have he (b : ℕ) (hb : m ≤ b) : VerifyAll P.wrapped b := by
    apply P.verify_odd (hm.trans hb)
    intro n hs ho
    subst b
    exact reject n ho hb
  have valid : Valid P.wrapped := by
    apply P.valid
    · intro n ho hp
      rcases lt_or_ge n.size m with h | h
      · exact small n ho h hp
      · exact Tree.success_of_credit (lt_trans zero_lt_one (profit n ho h hp))
    · intro n ho z ha
      obtain ⟨prime, pos, len⟩ := safe n ho z ha
      refine ⟨prime, pos, ?_⟩
      rcases lt_or_ge n.size m with h | h
      · exact len h
      have leaf : z ∈ (P.wrapped n).leaves := by
        rw [wrapped, ite_eq_left ho]
        exact Tree.accepted_leaf ha
      have fast := he _ h n rfl z leaf
      have cap : CM.V n.size ≤ budget n.size := by
        apply ((CM.V_le_U n.size).trans (CM.U_le_square (hm.trans h))).trans
        unfold budget
        nlinarith
      have := Tree.leaf_length leaf
      omega
  apply frozen_of_replay P.plan valid (E := m) (F := m) he
  intro b hb p hp hs
  have odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by
    intro eq
    have h₂ : Nat.size 2 ≤ 2 := Nat.size_le.mpr (by decide)
    rw [← eq] at h₂
    omega)
  subst b
  change (P.wrapped p).Pays p.size
  rw [Tree.pays_iff_credit, wrapped, ite_eq_left odd, Tree.credit]
  exact sub_pos.mpr (profit p odd hb hp)

end BitRace.Replay

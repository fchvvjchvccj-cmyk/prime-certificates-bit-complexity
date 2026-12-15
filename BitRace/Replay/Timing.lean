import BitRace.Replay.Bridge

/-! Verifier handoff. These results apply to this compiler specifically.
They do not require any private declarations from the verifier branch. -/

namespace BitRace.Replay

namespace Tree

/-- A completed leaf and its extensions have exactly the same core time.
The first extra bit, if any, is detected by the final verifier read. -/
theorem extend_leaf {t : Tree} {z : Bits} (hz : z ∈ t.leaves) (d : Bits) :
    t.time (z ++ d) = t.time z ∧ t.accept (z ++ d) = (t.accept z && d.isEmpty) := by
  induction t generalizing z with
  | halt =>
    simp [leaves] at hz
    subst z
    simp [time, accept]
  | tick t ih =>
    obtain ⟨ht, ha⟩ := ih hz
    exact ⟨congrArg Nat.succ ht, ha⟩
  | fork l r ihl ihr =>
    cases z with
    | nil => exact (nil_not_mem _ _ hz).elim
    | cons bit z =>
      cases bit
      · obtain ⟨ht, ha⟩ := ihl (left_mem.mp hz)
        exact ⟨congrArg Nat.succ ht, ha⟩
      · obtain ⟨ht, ha⟩ := ihr (right_mem.mp hz)
        exact ⟨congrArg Nat.succ ht, ha⟩

/-- A missing choice triggers immediate rejection. Even including that
rejecting halt the verifier needs at most the complete core time. -/
theorem truncated {t : Tree} {z c : Bits} (hz : z ∈ t.leaves)
    (pre : c <+: z) (ne : c ≠ z) : t.time c + 1 ≤ t.time z ∧ t.accept c = false := by
  refine ⟨?_, Bool.eq_false_iff.mpr (fun ha => ne (t.prefix_free (accepted_leaf ha) hz pre))⟩
  obtain ⟨d, rfl⟩ := pre
  induction t generalizing c with
  | halt =>
    simp [leaves] at hz
    exact (ne (by rw [hz.1, hz.2]; rfl)).elim
  | tick t ih => exact Nat.succ_le_succ (ih hz ne)
  | fork l r ihl ihr =>
    cases c with
    | nil =>
      cases d with
      | nil => exact (ne rfl).elim
      | cons bit d =>
        cases bit
        · exact Nat.succ_le_succ (l.time_pos _)
        · exact Nat.succ_le_succ (r.time_pos _)
    | cons bit c =>
      cases bit
      · exact Nat.succ_le_succ (ihl (left_mem.mp hz) (fun eq => ne (congrArg _ eq)))
      · exact Nat.succ_le_succ (ihr (right_mem.mp hz) (fun eq => ne (congrArg _ eq)))

/-- Test only rejected strings. For short leaves append one bit. For a
leaf at least as long as the static budget, cut it one bit below the budget:
the resulting rejecting prefix alone is too slow. -/
theorem rejection_complete {b : ℕ} (hb : 65 ≤ b) (t : Tree) :
    (∀ c : Bits, c.length ≤ budget b → t.accept c = false → t.time c + 1 < CM.V b) ↔
      ∀ z ∈ t.leaves, t.time z + 1 < CM.V b := by
  constructor
  · intro h z hz
    have cap : CM.V b ≤ budget b := by
      apply ((CM.V_le_U b).trans (CM.U_le_square hb)).trans
      unfold budget
      nlinarith
    by_cases len : z.length < budget b
    · obtain ⟨same, reject⟩ := extend_leaf hz [false]
      have hv := h (z ++ [false]) (by simp; omega) (by simp [reject])
      rw [same] at hv
      exact hv
    · let m := budget b - 1
      have pos : 0 < budget b := by unfold budget; omega
      have short : (z.take m).length = m := by
        rw [List.length_take, min_eq_left (by unfold m; omega)]
      have ne : z.take m ≠ z := by
        intro eq
        have he := congrArg List.length eq
        unfold m at *
        omega
      have bad := (truncated hz (List.take_prefix m z) ne).2
      have slow := take_time hz m
      have fast := h (z.take m) (by rw [short]; exact Nat.sub_le _ _) bad
      unfold m at *
      omega
  · intro h c _ _
    obtain ⟨z, hz, le⟩ := t.dominated c
    exact lt_of_le_of_lt (Nat.succ_le_succ le) (h z hz)

end Tree

/-- The two timing conditions requested in the E collaboration note,
stated directly on the compiled machines. -/
theorem replay_timing {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1)) :
    (∀ n, ∀ z ∈ (P.machine e).Z n, ∀ d : Bits,
      (P.machine e).v n (z ++ d) = (P.tree n).time z + 1) ∧
    (∀ n, ∀ z ∈ (P.machine e).Z n, ∀ c : Bits, c <+: z → c ≠ z →
      (P.machine e).v n c ≤ (P.tree n).time z) := by
  constructor
  · exact fun n z hz d => congrArg Nat.succ (Tree.extend_leaf (t := P.tree n) hz d).1
  · exact fun n z hz c pre ne => (Tree.truncated (t := P.tree n) hz pre ne).1

/-- E2 and E3 with independent thresholds. E1 follows for this compiler. -/
def PrimeRejections (M : Machines) : Prop :=
  ∃ e, ∀ b ≥ e, ∀ n : ℕ, n.Prime → n.size = b → ∀ c : Bits, c.length ≤ budget b →
    (M.ans n c).1 = false → M.v n c < CM.V b

def Nonprimes (M : Machines) : Prop :=
  ∃ e, ∀ b ≥ e, ∀ n : ℕ, ¬ n.Prime → n.size = b → ∀ c : Bits, c.length ≤ budget b →
    M.v n c < CM.V b

theorem verifier_iff_E23 {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    (entry : e (active P.start) = 0) (valid : Valid P.tree) :
    EF.VerifierJob (P.candidate e entry valid) ↔
      PrimeRejections (P.machine e) ∧ Nonprimes (P.machine e) := by
  let C := P.candidate e entry valid
  constructor
  · rintro ⟨m, h⟩
    have bound := fun b hb => (Integration.verifierBound_iff C.M b).mp
      ((EF.verifyAt_iff C b).mp (h b hb))
    exact ⟨⟨m, fun b hb n _ hs c hc _ => bound b hb n c hs hc⟩,
      ⟨m, fun b hb n _ hs c hc => bound b hb n c hs hc⟩⟩
  · rintro ⟨⟨u, h₂⟩, ⟨v, h₃⟩⟩
    refine ⟨max 65 (max u v), fun b hb => ?_⟩
    have h65 : 65 ≤ b := by omega
    apply (P.verifier_iff e entry valid h65).mpr
    intro n hs
    apply ((P.tree n).rejection_complete h65).mp
    intro c hc reject
    by_cases hp : n.Prime
    · exact h₂ b (by omega) n hp hs c hc reject
    · exact h₃ b (by omega) n hp hs c hc

end BitRace.Replay

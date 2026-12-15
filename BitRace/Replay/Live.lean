import BitRace.Replay.Shortcut

/-! A stack-free verifier prefix has only finitely many relevant states
for a fixed integer: control address, unread suffix, and whether the
certificate end marker has been observed. The output tape cannot be read. -/
namespace BitRace.StackSaving

variable {k : ℕ} {Q : Code k}

/-- There is a way of choosing the certificate that allows t steps
without a halt or a work-stack operation. Closed means that only the
empty certificate suffix is allowed from now on. -/
inductive Live (Q : Code k) : Fin (k+1) → Bits → Bool → ℕ → Prop where
  | zero {q x closed} : Live Q q x closed 0
  | read {q x closed t} (op : (Q q).1 = 1)
      (child : Live Q ((Q q).2.2 x.head?) x.tail closed t) : Live Q q x closed (t+1)
  | bit {q x t} (op : (Q q).1 = 2) (b : Bool)
      (child : Live Q ((Q q).2.2 (some b)) x false t) : Live Q q x false (t+1)
  | eof {q x closed t} (op : (Q q).1 = 2)
      (child : Live Q ((Q q).2.2 none) x true t) : Live Q q x closed (t+1)
  | emit {q x closed t} (op : (Q q).1 = 7)
      (child : Live Q ((Q q).2.2 none) x closed t) : Live Q q x closed (t+1)

namespace Live
variable {q : Fin (k+1)} {x xs : Bits} {closed : Bool} {t : ℕ}

theorem witness (h : Live Q q x closed t) (o : Bits) :
    ∃ c : Bits, c.length ≤ t ∧ (closed = true → c = []) ∧
      loop Q false t q x c [] [] o = none := by
  induction h generalizing o with
  | zero => exact ⟨[], le_rfl, fun _ => rfl, rfl⟩
  | read op _ ih =>
    obtain ⟨c, le, hc, eq⟩ := ih o
    exact ⟨c, Nat.le_succ_of_le le, hc, by rw [loop_step]; dsimp only; rw [op]; exact eq⟩
  | bit op b _ ih =>
    obtain ⟨c, le, _, eq⟩ := ih o
    exact ⟨b :: c, Nat.succ_le_succ le, by simp, by rw [loop_step]; dsimp only; rw [op]; exact eq⟩
  | eof op _ ih =>
    obtain ⟨c, le, hc, eq⟩ := ih o
    obtain rfl := hc rfl
    exact ⟨[], Nat.zero_le _, fun _ => rfl, by rw [loop_step]; dsimp only; rw [op]; exact eq⟩
  | @emit q x closed t op _ ih =>
    obtain ⟨c, le, hc, eq⟩ := ih ((Q q).2.1 :: o)
    exact ⟨c, Nat.le_succ_of_le le, hc, by rw [loop_step]; dsimp only; rw [op]; exact eq⟩

theorem pred (h : Live Q q x closed (t+1)) : Live Q q x closed t := by
  induction t generalizing q x closed with
  | zero => exact .zero
  | succ t ih =>
    cases h with
    | read op h => exact .read op (ih h)
    | bit op b h => exact .bit op b (ih h)
    | eof op h => exact .eof op (ih h)
    | emit op h => exact .emit op (ih h)

private def space (k : ℕ) (xs : Bits) : Finset (Fin (k+1) × Bits × Bool) :=
  Finset.univ ×ˢ xs.tails.toFinset ×ˢ Finset.univ

private noncomputable def stage (Q : Code k) (xs : Bits) (t : ℕ) := by
  classical
  exact (space k xs).filter (fun s => Live Q s.1 s.2.1 s.2.2 t)

private theorem mem_stage :
    (q, x, closed) ∈ stage Q xs t ↔ x <:+ xs ∧ Live Q q x closed t := by
  classical
  simp [stage, space, List.mem_tails]

private theorem down : stage Q xs (t+1) ⊆ stage Q xs t := by
  rintro ⟨p, y, e⟩ h
  obtain ⟨suf, live⟩ := mem_stage.mp h
  exact mem_stage.mpr ⟨suf, live.pred⟩

private theorem stable (h : stage Q xs t ⊆ stage Q xs (t+1)) :
    stage Q xs (t+1) ⊆ stage Q xs (t+2) := by
  have lift {a : Fin (k+1)} {y : Bits} {b : Bool} (s : y <:+ xs)
      (l : Live Q a y b t) : Live Q a y b (t+1) :=
    (mem_stage.mp (h (mem_stage.mpr ⟨s, l⟩))).2
  rintro ⟨q, x, closed⟩ mem
  obtain ⟨sub, run⟩ := mem_stage.mp mem
  apply mem_stage.mpr
  refine ⟨sub, ?_⟩
  cases run with
  | read op child => exact .read op (lift ((List.tail_suffix _).trans sub) child)
  | bit op b child => exact .bit op b (lift sub child)
  | eof op child => exact .eof op (lift sub child)
  | emit op child => exact .emit op (lift sub child)

private theorem stops_or_drops (Q : Code k) (xs : Bits) (t : ℕ) :
    stage Q xs t ⊆ stage Q xs (t+1) ∨
      (stage Q xs (t+1)).card + (t+1) ≤ (space k xs).card := by
  classical
  induction t with
  | zero =>
    by_cases h : stage Q xs 0 ⊆ stage Q xs 1
    · exact .inl h
    have drop := Finset.card_lt_card (Finset.ssubset_def.mpr ⟨down, h⟩)
    have start : (stage Q xs 0).card ≤ (space k xs).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    exact .inr (by omega)
  | succ t ih =>
    rcases ih with same | le
    · exact .inl (stable same)
    by_cases h : stage Q xs (t+1) ⊆ stage Q xs (t+2)
    · exact .inl h
    have drop := Finset.card_lt_card (Finset.ssubset_def.mpr ⟨down, h⟩)
    exact .inr (by omega)

/-- Only one extra step is needed to contradict a non-strict time bound. -/
theorem extend (h : Live Q q x closed t)
    (long : 2 * (k+1) * (x.length+1) ≤ t) : Live Q q x closed (t+1) := by
  have le : (space k x).card ≤ 2 * (k+1) * (x.length+1) := by
    have paths := List.toFinset_card_le x.tails
    rw [List.length_tails] at paths
    simp only [space, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
    nlinarith
  rcases stops_or_drops Q x t with same | drop
  · exact (mem_stage.mp (same (mem_stage.mpr ⟨show x <:+ x from ⟨[], rfl⟩, h⟩))).2
  · omega

end Live
end BitRace.StackSaving

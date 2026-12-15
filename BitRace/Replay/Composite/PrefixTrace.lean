import BitRace.Replay.Composite.SixPath

/-! 未删短字的真实交接和剩余选择带。 -/
namespace BitRace.Replay.Composite.ShortWord.Monotone

variable {d w i : ℕ} {z : Bits}

theorem ones_take (U : ℕ → Tree) (h : z ≠ List.replicate z.length true) :
    ∃ i < z.length, ∀ c : Bits,
      (ones U z.length).time (z ++ c) =
        (U i).time (z.drop (z.length-i) ++ c) + (z.length-i) ∧
      (ones U z.length).accept (z ++ c) = (U i).accept (z.drop (z.length-i) ++ c) := by
  induction z with
  | nil => exact (h rfl).elim
  | cons b z ih =>
    cases b with
    | false =>
      refine ⟨z.length,by simp,fun c => ?_⟩
      simp [ones,Tree.time,Tree.accept]
    | true =>
      obtain ⟨i,hi,hh⟩ := ih (by simpa [List.replicate_succ] using h)
      refine ⟨i,by simp; omega,fun c => ?_⟩
      rw [List.length_cons,show z.length+1-i=z.length-i+1 by omega,List.drop_succ_cons,
        List.cons_append,ones,Tree.time,Tree.accept,(hh c).1,(hh c).2]
      exact ⟨by omega,rfl⟩

theorem live (T : ℕ → ℕ → Tree) (h : ¬ banned z) :
    ∃ j < z.length, ∃ i < j, ∀ c : Bits,
      (tree T z.length).time (z ++ c) =
        (T j i).time (z.drop (z.length-i) ++ c) + (z.length-i) ∧
      (tree T z.length).accept (z ++ c) = (T j i).accept (z.drop (z.length-i) ++ c) := by
  induction z with
  | nil => exact (h ⟨0,0,rfl⟩).elim
  | cons b z ih =>
    cases b with
    | false =>
      have hn : ¬ banned z := by
        rintro ⟨l,r,rfl⟩
        exact h ⟨l+1,r,by rw [List.replicate_succ,List.cons_append]⟩
      obtain ⟨j,hj,i,hi,hh⟩ := ih hn
      refine ⟨j,by simp; omega,i,hi,fun c => ?_⟩
      rw [List.length_cons,show z.length+1-i=z.length-i+1 by omega,List.drop_succ_cons,
        List.cons_append,tree,Prefix.tree,Tree.time,Tree.accept]
      simp only [tree] at hh
      rw [(hh c).1,(hh c).2]
      exact ⟨by omega,rfl⟩
    | true =>
      have hn : z ≠ List.replicate z.length true := by
        intro he
        exact h ⟨0,z.length+1,by rw [List.replicate_succ,List.replicate_zero,List.nil_append,← he]⟩
      obtain ⟨i,hi,hh⟩ := ones_take (T z.length) hn
      refine ⟨z.length,by simp,i,hi,fun c => ?_⟩
      rw [List.length_cons,show z.length+1-i=z.length-i+1 by omega,List.drop_succ_cons,
        List.cons_append,tree,Prefix.tree,Tree.time,Tree.accept,(hh c).1,(hh c).2]
      exact ⟨by omega,rfl⟩

theorem take (hd : d ≤ w) (i : ℕ) :
    (Prefix.high w w i).take d = Prefix.high d w i := by
  induction d generalizing w i with
  | zero => simp [Prefix.high]
  | succ d ih =>
    cases w with
    | zero => omega
    | succ w =>
      rw [Prefix.high,Prefix.high,List.take_succ_cons,Nat.add_sub_cancel,ih (by omega)]

theorem whole (T : ℕ → ℕ → Tree) (hd : d ≤ w)
    (h : ¬ banned (Prefix.high d w i)) :
    let z := Prefix.high w w i
    ∃ j < d, ∃ r < j, ∀ c : Bits,
      (tree T d).time (z ++ c) = (T j r).time (z.drop (d-r) ++ c) + (d-r) ∧
      (tree T d).accept (z ++ c) = (T j r).accept (z.drop (d-r) ++ c) := by
  rw [← take hd] at h
  obtain ⟨j,hj,r,hr,ht⟩ := live T h
  rw [List.length_take,length,min_eq_left hd] at hj ht
  refine ⟨j,hj,r,hr,fun c => ?_⟩
  have hv := ht ((Prefix.high w w i).drop d ++ c)
  rw [← List.append_assoc,List.take_append_drop,← List.append_assoc] at hv
  have he : ∀ z : Bits, (z.take d).drop (d-r) ++ z.drop d = z.drop (d-r) := by
    intro z
    have hl : d-r ≤ (z.take d).length ∨ z.length < d := by rw [List.length_take]; omega
    rcases hl with h₁|h₁
    · rw [← List.drop_append_of_le_length h₁,List.take_append_drop]
    · simp [List.take_of_length_le h₁.le,List.drop_eq_nil_of_le h₁.le]
  simp only [he] at hv
  exact hv

theorem short_ones (U : ℕ → Tree) (h : i < d) :
    (ones U d).time (List.replicate i true) = i+1 ∧
    (ones U d).accept (List.replicate i true) = false := by
  induction i generalizing d with
  | zero => cases d with
    | zero => omega
    | succ d => exact ⟨rfl,rfl⟩
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨ht,ha⟩ := ih (by omega : i < d)
      simp [ones,List.replicate_succ,Tree.time,Tree.accept,ht,ha]

theorem short (T : ℕ → ℕ → Tree) (h : banned z) (hz : z.length < d) :
    (tree T d).time z = z.length+1 ∧ (tree T d).accept z = false := by
  obtain ⟨l,r,rfl⟩ := h
  induction l generalizing d with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,List.length_replicate] at hz ⊢
    cases d with
    | zero => omega
    | succ d =>
      cases r with
      | zero => exact ⟨rfl,rfl⟩
      | succ r =>
        obtain ⟨ht,ha⟩ := short_ones (T d) (by omega : r < d)
        simp [tree,Prefix.tree,List.replicate_succ,Tree.time,Tree.accept,ht,ha]
  | succ l ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [List.replicate_succ,List.cons_append,List.length_cons] at hz ⊢
      have hv := ih (Nat.lt_of_succ_lt_succ hz)
      simp only [tree] at hv
      rw [tree,Prefix.tree,Tree.time,Tree.accept,hv.1,hv.2]
      exact ⟨rfl,rfl⟩

end BitRace.Replay.Composite.ShortWord.Monotone

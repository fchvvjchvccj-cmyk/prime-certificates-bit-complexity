import BitRace.Replay.InputCost

/-! A finite-state bit language containing only prime integers is finite.
All integers below use the same low-bit-first encoding as the official machine.
The proof pumps a block that fixes a program counter, then returns to the
original residue by injectivity modulo an odd prime. -/

namespace BitRace.StackSaving

def prepend : Bits → ℕ → ℕ
  | [], n => n
  | d :: ds, n => Nat.bit d (prepend ds n)

theorem prepend_append (a b : Bits) (n : ℕ) :
    prepend (a ++ b) n = prepend a (prepend b n) := by
  induction a <;> simp [prepend, *]

theorem prepend_ge (a : Bits) (n : ℕ) : n ≤ prepend a n := by
  induction a with
  | nil => exact le_rfl
  | cons d ds ih => rw [prepend, Nat.bit_val]; omega

theorem prepend_pos (a : Bits) {n : ℕ} (hn : 0 < n) : 0 < prepend a n :=
  hn.trans_le (prepend_ge a n)

theorem prepend_bits (a : Bits) {n : ℕ} (hn : 0 < n) :
    (prepend a n).bits = a ++ n.bits := by
  induction a with
  | nil => rfl
  | cons d ds ih =>
    rw [prepend, Nat.bits_append_bit _ _ (fun h => ((prepend_pos ds hn).ne' h).elim), ih]
    rfl

theorem prepend_mono (a : Bits) : StrictMono (prepend a) := by
  intro x y h
  induction a with
  | nil => exact h
  | cons d ds ih => rw [prepend, prepend, Nat.bit_val, Nat.bit_val]; omega

theorem grows {a : Bits} (ne : a ≠ []) {x : ℕ} (pos : 0 < x) :
    x < prepend a x := by
  cases a with
  | nil => contradiction
  | cons d ds =>
    have := prepend_ge ds x
    rw [prepend, Nat.bit_val]
    omega

theorem repr {n : ℕ} (pos : 0 < n) : ∃ a : Bits, n = prepend a 1 ∧ n.size = a.length + 1 := by
  induction n using Nat.binaryRec' with
  | zero => contradiction
  | bit w n h ih =>
    by_cases z : n = 0
    · subst n
      rw [h rfl]
      exact ⟨[], rfl, Nat.size_one⟩
    obtain ⟨a, ha, hs⟩ := ih (Nat.pos_of_ne_zero z)
    refine ⟨w :: a, by rw [prepend, ← ha], ?_⟩
    rw [Nat.size_bit pos.ne', hs, List.length_cons]

theorem mod_prepend (a : Bits) {p x y : ℕ} (odd : Odd p) :
    prepend a x ≡ prepend a y [MOD p] ↔ x ≡ y [MOD p] := by
  induction a with
  | nil => exact Iff.rfl
  | cons d ds ih =>
    rw [prepend, prepend, Nat.bit_val, Nat.bit_val]
    exact ⟨fun h => ih.mp (Nat.ModEq.cancel_left_of_coprime odd.coprime_two_right
      (Nat.ModEq.add_right_cancel' _ h)), fun h => ((ih.mpr h).mul_left 2).add_right _⟩

/-- Strictly ordered pair of distinct indices with the same image. -/
private theorem collide {α : Type} [Fintype α] {m : ℕ} (f : Fin (m+1) → α)
    (h : Fintype.card α ≤ m) : ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
  exact (lt_or_gt_of_ne ne).elim (fun lt => ⟨i, j, lt, eq⟩) (fun lt => ⟨j, i, lt, eq.symm⟩)

theorem returns (a : Bits) (x : ℕ) {p : ℕ} (hp : 0 < p) (odd : Odd p) :
    ∃ m : ℕ, 0 < m ∧ (prepend a)^[m] x ≡ x [MOD p] := by
  let f (i : Fin (p+1)) : Fin p := ⟨(prepend a)^[i.val] x % p, Nat.mod_lt _ hp⟩
  obtain ⟨i, j, lt, eq⟩ := collide f (by simp)
  have cancel (k y z : ℕ) (h : (prepend a)^[k] y ≡ (prepend a)^[k] z [MOD p]) :
      y ≡ z [MOD p] := by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact ih ((mod_prepend a odd).mp h)
  have he : (prepend a)^[j.val] x ≡ (prepend a)^[i.val] x [MOD p] :=
    congrArg Fin.val eq.symm
  refine ⟨j.val - i.val, by omega, cancel i.val _ _ ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt lt)]
  exact he

/-- Choose one accepting run. There is no need to determinize the machine:
one program counter for each unread suffix is enough. -/
private theorem path {α : Type} (L : α → Bits → Prop)
    (step : ∀ (p : α) (d : Bool) (u : Bits), L p (d :: u) →
      ∃ q, L q u ∧ ∀ y, L q y → L p (d :: y))
    (w : Bits) (p : α) (h : L p (w ++ [true])) :
    ∃ s : ℕ → α, s 0 = p ∧
      (∀ i ≤ w.length, L (s i) (w.drop i ++ [true])) ∧
      ∀ i j, i ≤ j → j ≤ w.length → ∀ z, L (s j) z →
        L (s i) ((w.drop i).take (j-i) ++ z) := by
  induction w generalizing p with
  | nil =>
    refine ⟨fun _ => p, rfl, fun i _ => ?_, fun i j _ _ z hz => ?_⟩
    · simpa using h
    · simpa using hz
  | cons b w ih =>
    obtain ⟨q, next, back⟩ := step p b (w ++ [true]) h
    obtain ⟨s, zero, mem, lift⟩ := ih q next
    let r : ℕ → α := fun i => match i with | 0 => p | n+1 => s n
    refine ⟨r, rfl, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simpa [r] using h
      | succ i => simpa [r] using mem i (by simp at hi; exact hi)
    · intro i j le hj z hz
      cases i with
      | zero =>
        cases j with
        | zero => simpa using hz
        | succ j =>
          have tail := lift 0 j (Nat.zero_le _) (by simpa using hj) z hz
          rw [zero, List.drop_zero, Nat.sub_zero] at tail
          simpa [r] using back _ tail
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          simpa [r] using lift i j (by omega) (by simpa using hj) z hz

/-- Pumping on the low-bit-first word. A final high 1 remains outside
the repeated block, so every word represents a canonical integer. -/
theorem pump {α : Type} [Fintype α] (L : α → Bits → Prop)
    (step : ∀ (p : α) (d : Bool) (u : Bits), L p (d :: u) →
      ∃ q, L q u ∧ ∀ y, L q y → L p (d :: y))
    {q : α} {p : ℕ} (hp : p.Prime) (large : max 3 (Fintype.card α + 1) ≤ p.size)
    (accepted : L q p.bits) : ∃ n : ℕ, p < n ∧ p ∣ n ∧ L q n.bits := by
  obtain ⟨w, hw, len⟩ := repr hp.pos
  rw [hw, prepend_bits _ Nat.one_pos, Nat.one_bits] at accepted
  obtain ⟨s, initial, mem, lift⟩ := path L step w q accepted
  let g (i : Fin (w.length+1)) := s i.val
  obtain ⟨i, j, lt, eq⟩ := collide g (by omega)
  change s i.val = s j.val at eq
  let a := w.take i.val
  let b := (w.drop i.val).take (j.val - i.val)
  let c := w.drop j.val
  let x := prepend c 1
  have pos : 0 < x := prepend_pos _ Nat.one_pos
  have bne : b ≠ [] := by
    have h : 0 < b.length := by
      simp only [b, List.length_take, List.length_drop]
      omega
    exact List.ne_nil_of_length_pos h
  have split : w.drop i.val = b ++ c := by
    unfold b c
    have h := List.take_append_drop (j.val - i.val) (w.drop i.val)
    rw [List.drop_drop, Nat.add_sub_of_le (le_of_lt lt)] at h
    exact h.symm
  have pe : p = prepend a (prepend b x) := by
    rw [hw]
    change prepend w 1 = prepend a (prepend b (prepend c 1))
    rw [← prepend_append b, ← split, ← prepend_append, show a ++ w.drop i.val = w from
      List.take_append_drop _ _]
  have odd := hp.odd_of_ne_two (by
    intro h
    have : Nat.size 2 ≤ 2 := Nat.size_le.mpr (by decide)
    rw [h] at large
    omega)
  obtain ⟨m, hm, ret⟩ := returns b x hp.pos odd
  have aux (u : ℕ) :
      x ≤ (prepend b)^[u] x ∧ L (s j.val) ((prepend b)^[u] x).bits := by
    induction u with
    | zero =>
      refine ⟨le_rfl, ?_⟩
      change L (s j.val) (prepend c 1).bits
      rw [prepend_bits c Nat.one_pos, Nat.one_bits]
      exact mem j.val (by omega)
    | succ u ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1.trans (prepend_ge _ _), ?_⟩
      rw [prepend_bits b (pos.trans_le ih.1), ← eq]
      exact lift i.val j.val (by omega) (by omega) _ ih.2
  have more : x < (prepend b)^[m] x := by
    obtain _ | m := m
    · contradiction
    rw [Function.iterate_succ_apply']
    exact (aux m).1.trans_lt (grows bne (pos.trans_le (aux m).1))
  refine ⟨prepend a (prepend b ((prepend b)^[m] x)), ?_, ?_, ?_⟩
  · exact pe.trans_lt (prepend_mono a (prepend_mono b more))
  · have hd := (mod_prepend a odd).mpr ((mod_prepend b odd).mpr ret)
    rw [← pe] at hd
    exact Nat.modEq_zero_iff_dvd.mp (hd.trans (dvd_refl p).modEq_zero_nat)
  · have h := aux (m+1)
    rw [Function.iterate_succ_apply'] at h
    rw [prepend_bits a (pos.trans_le h.1), ← initial]
    have hit := lift 0 i.val (Nat.zero_le _) (by omega) _ (eq.symm ▸ h.2)
    rw [List.drop_zero, Nat.sub_zero] at hit
    exact hit

end BitRace.StackSaving

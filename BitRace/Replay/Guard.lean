import BitRace.Replay.Credit

/-! A finite fast path for even inputs. It reuses the low-bit read of any
program that starts by reading the integer. The input encoding is unchanged. -/

namespace BitRace.Replay

/-- On odd n the first bit has already been consumed. The remaining program
still has to handle n = 1. There is no obligation on even inputs here. -/
structure OddPlan (S : Type) where
  K : S → Cmd S
  start : S
  tree : ℕ → Tree
  runs : ∀ n : ℕ, n % 2 = 1 → Runs K start n.bits.tail [] [] (tree n)

namespace OddPlan

inductive Extra where
  | first | second | third | toss | yes | no
  deriving DecidableEq

instance : Fintype Extra :=
  ⟨{.first, .second, .third, .toss, .yes, .no}, by intro x; cases x <;> simp⟩

variable {S : Type} (P : OddPlan S)

def lift : Cmd S → Cmd (S ⊕ Extra)
  | .halt ok => .halt ok
  | .read j => .read (fun v => .inl (j v))
  | .toss j => .toss (fun v => .inl (j v))
  | .putA v q => .putA v (.inl q)
  | .getA j => .getA (fun v => .inl (j v))
  | .putB v q => .putB v (.inl q)
  | .getB j => .getB (fun v => .inl (j v))

def control : S ⊕ Extra → Cmd (S ⊕ Extra)
  | .inl s => lift (P.K s)
  | .inr .first => .read (fun v => match v with
      | none => .inr .no
      | some false => .inr .second
      | some true => .inl P.start)
  | .inr .second => .read (fun v => if v = some true then .inr .third else .inr .no)
  | .inr .third => .read (fun v => if v.isNone then .inr .toss else .inr .no)
  | .inr .toss => .toss (fun _ => .inr .yes)
  | .inr .yes => .halt true
  | .inr .no => .halt false

theorem lifted {s : S} {x a b : Bits} {t : Tree} (h : Runs P.K s x a b t) :
    Runs P.control (.inl s) x a b t := by
  induction h with
  | halt h => exact .halt (by rw [control, h]; rfl)
  | read h _ ih => exact .read (by rw [control, h]; rfl) ih
  | toss h _ _ ihl ihr => exact .toss (by rw [control, h]; rfl) ihl ihr
  | putA h _ ih => exact .putA (by rw [control, h]; rfl) ih
  | getA h _ ih => exact .getA (by rw [control, h]; rfl) ih
  | putB h _ ih => exact .putB (by rw [control, h]; rfl) ih
  | getB h _ ih => exact .getB (by rw [control, h]; rfl) ih

def wrapped (n : ℕ) : Tree :=
  if n % 2 = 1 then .tick (P.tree n)
  else if n = 0 then .tick (.halt false)
  else if n = 2 then .tick (.tick (.tick (.fork (.halt true) (.halt true))))
  else if n % 4 = 0 then .tick (.tick (.halt false))
  else .tick (.tick (.tick (.halt false)))

theorem odd_bits {n : ℕ} (h : n % 2 = 1) : n.bits = true :: (n / 2).bits :=
  (congrArg Nat.bits (show n = 2 * (n / 2) + 1 by omega)).trans (Nat.bit1_bits _)

theorem wrapped_runs (n : ℕ) : Runs P.control (.inr .first) n.bits [] [] (P.wrapped n) := by
  by_cases odd : n % 2 = 1
  · have next := P.lifted (P.runs n odd)
    rw [odd_bits odd, List.tail_cons] at next
    rw [wrapped, ite_eq_left odd, odd_bits odd]
    exact .read rfl next
  rw [wrapped, ite_eq_right odd]
  by_cases zero : n = 0
  · subst n
    rw [ite_eq_left rfl, Nat.zero_bits]
    exact .read rfl (.halt rfl)
  rw [ite_eq_right zero]
  by_cases two : n = 2
  · subst n
    rw [ite_eq_left rfl, show Nat.bits 2 = [false, true] by
      rw [show 2 = 2 * 1 by decide, Nat.bit0_bits _ (by decide), Nat.one_bits]]
    exact .read rfl (.read rfl (.read rfl (.toss rfl (.halt rfl) (.halt rfl))))
  rw [ite_eq_right two]
  have bits : n.bits = false :: (n / 2).bits :=
    (congrArg Nat.bits (show n = 2 * (n / 2) by omega)).trans (Nat.bit0_bits _ (by omega))
  rw [bits]
  by_cases four : n % 4 = 0
  · have second : (n / 2).bits = false :: (n / 4).bits :=
      (congrArg Nat.bits (show n / 2 = 2 * (n / 4) by omega)).trans
        (Nat.bit0_bits _ (by omega))
    rw [ite_eq_left four, second]
    exact .read rfl (.read rfl (.halt rfl))
  · have second : (n / 2).bits = true :: (n / 4).bits :=
      (congrArg Nat.bits (show n / 2 = 2 * (n / 4) + 1 by omega)).trans (Nat.bit1_bits _)
    rw [ite_eq_right four, second]
    cases bits4 : (n / 4).bits with
    | nil =>
      have h := Nat.size_eq_bits_len (n / 4)
      rw [bits4, List.length_nil] at h
      have := Nat.size_eq_zero.mp h.symm
      omega
    | cons => exact .read rfl (.read rfl (.read rfl (.halt rfl)))

def plan : Plan (S ⊕ Extra) := ⟨P.control, .inr .first, P.wrapped, P.wrapped_runs⟩

/-- Even nonprimes are rejected within five verifier steps, for every string. -/
theorem even_limit {n : ℕ} (h : n % 2 = 0) (hne : n ≠ 2) (c : Bits) :
    (P.wrapped n).accept c = false ∧ (P.wrapped n).time c + 1 ≤ 5 := by
  unfold wrapped
  simp only [h, Nat.zero_ne_one, ↓reduceIte, hne]
  split_ifs <;> simp [Tree.accept, Tree.time]

theorem valid (cover : ∀ n : ℕ, n % 2 = 1 → n.Prime → ∃ z, (P.tree n).accept z = true)
    (sound : ∀ n : ℕ, n % 2 = 1 → ∀ z, (P.tree n).accept z = true →
      n.Prime ∧ 0 < z.length ∧ z.length ≤ budget n.size) : Valid P.wrapped := by
  constructor
  · intro n hp
    rcases hp.eq_two_or_odd with rfl | odd
    · exact ⟨[false], by simp [wrapped, Tree.accept]⟩
    · rw [wrapped, ite_eq_left odd]
      exact cover n odd hp
  · intro n z ha
    by_cases odd : n % 2 = 1
    · rw [wrapped, ite_eq_left odd] at ha
      exact sound n odd z ha
    by_cases two : n = 2
    · subst n
      have hz := Tree.accepted_leaf ha
      simp [wrapped, Tree.leaves] at hz
      rcases hz with rfl | rfl <;> exact ⟨Nat.prime_two, by decide, by decide⟩
    · rw [(P.even_limit (by omega : n % 2 = 0) two z).1] at ha
      contradiction

/-- The old initial read is replaced, not duplicated. A new controller
without such a read must count one extra core step. -/
theorem reuse_read (Q : Plan S) {j : Option Bool → S} (h : Q.K Q.start = .read j) :
    ∃ P : OddPlan S, ∀ n : ℕ, n % 2 = 1 → P.wrapped n = Q.tree n := by
  have step (n : ℕ) : ∃ t : Tree, n % 2 = 1 →
      Runs Q.K (j (some true)) n.bits.tail [] [] t ∧ Q.tree n = .tick t := by
    by_cases ho : n % 2 = 1
    · have r := Q.runs n
      generalize ht : Q.tree n = a at r
      cases r with
      | read ins next =>
        rw [h] at ins
        cases ins
        rw [odd_bits ho] at next ⊢
        exact ⟨_, fun _ => ⟨next, rfl⟩⟩
      | _ => simp_all
    · exact ⟨.halt false, fun e => (ho e).elim⟩
  choose t ht using step
  let R : OddPlan S := ⟨Q.K, j (some true), t, fun n hn => (ht n hn).1⟩
  exact ⟨R, fun n hn => by rw [wrapped, ite_eq_left hn]; exact (ht n hn).2.symm⟩

end OddPlan
end BitRace.Replay

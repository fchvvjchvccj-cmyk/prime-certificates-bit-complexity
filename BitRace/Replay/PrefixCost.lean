import BitRace.Replay.PrefixScan

/-! Count the actual requests in the arithmetic transcript. In particular,
once a factor was dropped, no final power at the current exponent is needed. -/
namespace BitRace.ShortOrder.Prefix
open EF.Criterion EF.Criterion.LargeOrder

variable {n a e f c q : ℕ} {seen : Bool} {l : List ℕ} {auth : ℕ → Bool}

/-- When no power was seen, at most one extra test may be requested. -/
def extra (seen : Bool) : ℕ := if seen then 0 else 1

theorem requests (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) (e f c : ℕ) (seen : Bool) :
    let r := scan auth n a l e f c seen
    r.powers.length ≤ l.length + extra seen ∧ r.certify.length ≤ l.length := by
  have stop (e c : ℕ) (seen : Bool) (l : List ℕ) :
      (finish n a e c seen).powers.length ≤ l.length + extra seen ∧
        (finish n a e c seen).certify.length ≤ l.length := by
    cases seen <;> simp [finish, withPower, pay, reject, extra]
    split <;> simp
  induction l generalizing e f c seen with
  | nil =>
    rw [scan]
    split
    · exact stop _ _ _ _
    · split <;> simp [reject]
  | cons q l ih =>
    rw [scan]
    split
    · exact stop _ _ _ _
    split
    case isFalse => simp [reject]
    simp only [List.length_cons, withPower, withCheck]
    split
    case isFalse => simp [reject]
    split
    · have h := ih (e/q) f c true
      simp only [List.length_cons]
      simp [extra] at h
      omega
    · split
      · have h := ih e (f*q) (accumulate n c (Binary.compute n a (e/q)).1) seen
        simp only [List.length_cons]
        omega
      · simp [reject]
        omega

theorem seen_no_main (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) (e f c : ℕ)
    (pos : 0 < e) : ∀ x ∈ (scan auth n a l e f c true).powers, x < e := by
  induction l generalizing e f c with
  | nil =>
    rw [scan]
    split
    · simp [finish,pay]
    · split <;> simp [reject]
  | cons q l ih =>
    rw [scan]
    split
    · simp [finish,pay]
    split
    case isFalse => simp [reject]
    simp only [withPower,withCheck]
    split
    case isFalse => simp [reject]
    next h =>
      have lt := Nat.div_lt_self pos (show 1 < q from h.1)
      have lower := Nat.div_pos (Nat.le_of_dvd pos h.2.1) (by omega : 0 < q)
      split
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|mem
        · exact lt
        · exact (ih _ _ _ lower _ mem).trans lt
      · split
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|mem
          · exact lt
          · exact ih _ _ _ pos _ mem
        · simpa [reject] using lt

/-- A successful first division by q removes the original main power,
even if the suffix is hostile. -/
theorem first_drop (lo : ¬Long n f) (hi : Long n e)
    (ok : 2 ≤ q ∧ q ∣ e ∧ f ∣ e/q) (pos : 0 < e) (yes : a^(e/q) % n = 1) :
    let r := scan auth n a (q::l) e f c false
    r.powers.length ≤ l.length + 1 ∧ ∀ x ∈ r.powers, x ≤ e/q := by
  rw [scan, ite_eq_right lo, ite_eq_left hi]
  simp only [ite_eq_left ok, Binary.value, yes, ite_true, withPower, List.length_cons]
  have size := (requests auth n a l (e/q) f c true).1
  simp [extra] at size
  constructor
  · omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact le_rfl
    · have lower := Nat.div_pos (Nat.le_of_dvd pos ok.2.1) (by have := ok.1; omega : 0 < q)
      exact (seen_no_main _ _ _ _ _ _ _ lower _ mem).le

end BitRace.ShortOrder.Prefix

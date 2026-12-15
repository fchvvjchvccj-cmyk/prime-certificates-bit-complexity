import BitRace.Replay.PrefixInvariant

/-! Record the exact modular exponent requests and factor certifications
of the arithmetic procedure. Length checks and other work still have to
be implemented and timed in the two-stack model. -/
namespace BitRace.ShortOrder.Prefix
open EF.Criterion EF.Criterion.LargeOrder

structure Report where
  yes : Bool
  powers : List ℕ
  certify : List ℕ
  gcd : Option ℕ

def reject : Report := ⟨false,[],[],none⟩
def withPower (e : ℕ) (r : Report) := {r with powers := e :: r.powers}
def withCheck (q : ℕ) (r : Report) := {r with certify := q :: r.certify}
def pay (n c : ℕ) : Report := ⟨decide (n.Coprime c),[],[],some c⟩

def finish (n a e c : ℕ) (seen : Bool) : Report :=
  if seen then pay n c
  else withPower e (if (Binary.compute n a e).1 = 1 then pay n c else reject)

/-- e is the current exponent, f the retained product. Division is
checked exactly even on adversarial lists. Only retained entries need
a primality check, and no list entry is inspected after Long holds. -/
def scan (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) (e f c : ℕ) (seen : Bool) : Report :=
  if Long n f then finish n a e c seen
  else if Long n e then
    match l with
    | [] => reject
    | q :: rest =>
      if 2 ≤ q ∧ q ∣ e ∧ f ∣ e / q then
        let v := (Binary.compute n a (e/q)).1
        withPower (e/q) (if v = 1 then scan auth n a rest (e/q) f c true
          else withCheck q (if auth q then
            scan auth n a rest e (f*q) (accumulate n c v) seen else reject))
      else reject
  else reject

def test (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) : Report :=
  if 0 < a ∧ a < n then scan auth n a l (n-1) 1 1 false else reject

variable {n a e f c q : ℕ} {l : List ℕ} {seen : Bool} {auth : ℕ → Bool}

theorem finish_iff (hn : 1 < n) :
    (finish n a e c seen).yes = true ↔
      (seen = true ∨ a^e ≡ 1 [MOD n]) ∧ n.Coprime c := by
  cases seen <;> simp [finish, pay, withPower, reject, Binary.value, Nat.ModEq, Nat.mod_eq_of_lt hn]
  split <;> simp_all

theorem finish_sound (hn : 1 < n) (ha : 0 < a) (dv : f ∣ e) (big : Long n f)
    (t : Pending n a e f c seen) (h : (finish n a e c seen).yes = true) : n.Prime := by
  obtain ⟨k,rfl⟩ := dv
  obtain ⟨unit,g⟩ := (finish_iff hn).mp h
  exact retained_sound hn ha big (t.track (unit.elim t.valid id)) g

theorem scan_sound (hn : 1 < n) (ha : 0 < a) (dv : f ∣ e)
    (safe : ∀ q, auth q = true → Nat.Prime q) (t : Pending n a e f c seen)
    (yes : (scan auth n a l e f c seen).yes = true) : n.Prime := by
  induction l generalizing e f c seen with
  | nil =>
    rw [scan] at yes
    split at yes
    · exact finish_sound hn ha dv (by assumption) t yes
    · split at yes <;> contradiction
  | cons q l ih =>
    rw [scan] at yes
    split at yes
    · exact finish_sound hn ha dv (by assumption) t yes
    split at yes
    case isFalse => contradiction
    simp only [Binary.value, withPower, withCheck] at yes
    split at yes
    case isFalse => contradiction
    next h =>
      obtain ⟨_,dvd,fd⟩ := h
      have eq : e / q * q = e := Nat.div_mul_cancel dvd
      have old : Pending n a (e / q * q) f c seen := by rwa [eq]
      split at yes
      next ok =>
        have unit : a ^ (e/q) ≡ 1 [MOD n] := by
          rwa [Nat.ModEq, Nat.mod_eq_of_lt hn]
        exact ih fd (on_drop fd old unit) yes
      next no =>
        split at yes
        next good =>
          have ne : ¬ a^(e/q) ≡ 1 [MOD n] := by
            rwa [Nat.ModEq, Nat.mod_eq_of_lt hn]
          have tn := on_keep hn ha (safe q good) old ne
          have df := Nat.mul_dvd_mul_right fd q
          rw [eq] at tn df
          exact ih df tn yes
        next => contradiction

theorem sound (safe : ∀ q, auth q = true → Nat.Prime q) (yes : (test auth n a l).yes = true) :
    n.Prime := by
  rw [test] at yes
  split at yes
  next h => exact scan_sound (by omega) h.1 (one_dvd _) safe (start _ _ _) yes
  next => contradiction

end BitRace.ShortOrder.Prefix

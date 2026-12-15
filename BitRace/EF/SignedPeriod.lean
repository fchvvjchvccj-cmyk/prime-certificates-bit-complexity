import Init

/-!
# A signed local period suffices without a second field

Only the natural number endpoint is proved here.  The local premise is
required on every prime divisor, not only at one such divisor.  It is the
obligation to be supplied by an independent trace or other order argument.
No assertion about computing those orders, generating fields or clock
bounds is made here.
-/

namespace BitRace.EF.SignedPeriod

def PrimeByDivisors (n : Nat) : Prop :=
  1 < n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

def Signed (m q : Nat) : Prop :=
  m ∣ q - 1 ∨ m ∣ q + 1

def Local (m n : Nat) : Prop :=
  ∀ q : Nat, PrimeByDivisors q → q ∣ n → Signed m q

theorem divisor_exists {n : Nat} (hn : 1 < n) :
    ∃ q : Nat, PrimeByDivisors q ∧ q ∣ n := by
  induction n using Nat.strongRecOn with | ind n ih
  apply Classical.byContradiction
  intro h
  apply h
  refine ⟨n, ⟨hn, ?_⟩, Nat.dvd_refl n⟩
  intro d hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  by_cases he : d = n
  · exact Or.inr he
  have hp := Nat.pos_of_dvd_of_pos hd (by omega)
  have hu := Nat.le_of_dvd (by omega) hd
  obtain ⟨q, hq, hqd⟩ := ih d (by omega) (by omega)
  exact False.elim (h ⟨q, hq, Nat.dvd_trans hqd hd⟩)

/-- Both signs include the endpoint q = 2 m - 1 on the negative side. -/
theorem signed_floor {q m : Nat} (hq : 1 < q) (ho : ¬ 2 ∣ q) (hm : ¬ 2 ∣ m)
    (hs : Signed m q) : 2 * m - 1 ≤ q := by
  have bound : ∀ x : Nat, 0 < x → m ∣ x → 2 ∣ x → 2 * m ≤ x := by
    intro x hx hx0 hx2
    obtain ⟨k, hk⟩ := hx0
    have hk2 : 2 ≤ k := by
      by_cases h0 : k = 0
      · rw [h0, Nat.mul_zero] at hk
        omega
      by_cases h1 : k = 1
      · rw [h1, Nat.mul_one] at hk
        rw [hk] at hx2
        exact False.elim (hm hx2)
      omega
    rw [hk, Nat.mul_comm m k]
    exact Nat.mul_le_mul_right m hk2
  rcases hs with h | h
  · have h' := bound (q - 1) (by omega) h (by omega)
    omega
  · have h' := bound (q + 1) (by omega) h (by omega)
    omega

/-- Strictness is essential: repeated prime factors are not excluded by
the local condition alone. -/
theorem prime_of_local {n m : Nat} (hn : 1 < n) (ho : ¬ 2 ∣ n)
    (hm : ¬ 2 ∣ m) (hs : n < (2 * m - 1) ^ 2) (hl : Local m n) :
    PrimeByDivisors n := by
  have lower : ∀ d : Nat, 1 < d → d ∣ n → 2 * m - 1 ≤ d := by
    intro d hd hdn
    obtain ⟨q, hq, hqd⟩ := divisor_exists hd
    have hqn := Nat.dvd_trans hqd hdn
    have hqo : ¬ 2 ∣ q := fun h => ho (Nat.dvd_trans h hqn)
    exact Nat.le_trans (signed_floor hq.1 hqo hm (hl q hq hqn))
      (Nat.le_of_dvd (by omega) hqd)
  refine ⟨hn, ?_⟩
  intro d hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  by_cases he : d = n
  · exact Or.inr he
  have hp := Nat.pos_of_dvd_of_pos hd (by omega)
  have hdl := lower d (by omega) hd
  obtain ⟨r, hr⟩ := hd
  have hr1 : 1 < r := by
    by_cases hz : r = 0
    · rw [hz, Nat.mul_zero] at hr
      omega
    by_cases hu : r = 1
    · rw [hu, Nat.mul_one] at hr
      omega
    omega
  have hrl := lower r hr1 ⟨d, hr.trans (Nat.mul_comm d r)⟩
  rw [hr, Nat.pow_two] at hs
  exact False.elim (Nat.not_le_of_gt hs (Nat.mul_le_mul hdl hrl))

/-- Exact coverage of the integer gate, not witness construction. -/
theorem local_iff {n m : Nat} (hn : 1 < n) (ho : ¬ 2 ∣ n)
    (hm : ¬ 2 ∣ m) (hs : n < (2 * m - 1) ^ 2) :
    Local m n ↔ PrimeByDivisors n ∧ Signed m n := by
  constructor
  · intro h
    have hp := prime_of_local hn ho hm hs h
    exact ⟨hp, h n hp (Nat.dvd_refl n)⟩
  · intro h q hq hqn
    rcases h.1.2 q hqn with he | he
    · have hu := hq.1
      omega
    · rw [he]
      exact h.2

/-- The ratio 53 / 168 is certified by exact, fixed integers. -/
theorem ternary_budget {b e : Nat} (hb : 53 * b ≤ 168 * e) :
    2 ^ b ≤ (2 * 3 ^ e - 1) ^ 2 := by
  have hg := Nat.one_le_pow e 3 (by decide)
  refine Nat.le_trans (m := ((3 : Nat) ^ e) ^ 2) ?_ (Nat.pow_le_pow_left (by omega) 2)
  apply (Nat.pow_le_pow_iff_left (show 53 ≠ 0 by decide)).mp
  calc
    (2 ^ b) ^ 53 = 2 ^ (53 * b) := (Nat.pow_mul' 2 53 b).symm
    _ ≤ 2 ^ (168 * e) := Nat.pow_le_pow_right (by decide) hb
    _ = (2 ^ 168) ^ e := Nat.pow_mul 2 168 e
    _ ≤ (3 ^ 106) ^ e := Nat.pow_le_pow_left (by decide) e
    _ = ((3 ^ e) ^ 2) ^ 53 := by
      rw [← Nat.pow_mul 3 106 e, Nat.pow_mul' 3 106 e, ← Nat.pow_mul (3 ^ e) 2 53]

def layers (b : Nat) : Nat := (53 * b + 167) / 168

theorem ternary_iff {n b : Nat} (hn : 1 < n) (ho : ¬ 2 ∣ n) (hb : n < 2 ^ b) :
    Local (3 ^ layers b) n ↔ PrimeByDivisors n ∧ Signed (3 ^ layers b) n := by
  have hh : 53 * b ≤ 168 * layers b := by
    unfold layers
    omega
  have hm : ¬ 2 ∣ 3 ^ layers b := by
    intro h
    have h0 := Nat.mod_eq_zero_of_dvd h
    rw [Nat.pow_mod, show 3 % 2 = 1 by decide, Nat.one_pow] at h0
    omega
  exact local_iff hn ho hm (Nat.lt_of_lt_of_le hb (ternary_budget hh))

end BitRace.EF.SignedPeriod

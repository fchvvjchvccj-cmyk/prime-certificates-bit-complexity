import Mathlib.Data.ZMod.Basic
import BitRace.EF.QuietCrt

/-!
# A trace-order interface lifted from one factor to every factor

The trace and its identities are explicit theorem parameters.  This module
proves the actual ring transport, including for non-squarefree input, but
does not reproduce the upstream finite field argument.  Its public
input and output are made explicit.  The auxiliary CRT modulus is purely logical.
-/

namespace BitRace.EF.TraceCrt

open BitRace.EF.SignedPeriod

variable (T : (n : ℕ) → ZMod n → ℕ → ZMod n)

/-- Naturality on quotient rings, the first component of mapTrace. -/
def Natural : Prop :=
  ∀ {s t : ℕ} (f : ZMod s →+* ZMod t) (x : ZMod s) (j : ℕ),
    f (T s x j) = T t (f x) j

/-- The unmodified existential extraction interface, including the
divisibility hypothesis on the modulus and a general list of drops. -/
def Extract : Prop :=
  ∀ {n P : ℕ}, 1 < n → Odd n → P ∣ n + 1 → ∀ x : ZMod n,
    T n x P = 2 → ∀ L : List ℕ, (∀ j ∈ L, j ∣ P) →
      (L.map (fun j => T n x j - 2)).prod ≠ 0 →
      ∃ p E : ℕ, p.Prime ∧ p ∣ n ∧ E ∣ P ∧
        (E ∣ p - 1 ∨ E ∣ p + 1) ∧ ∀ j ∈ L, ¬ E ∣ j

theorem distinct {q : ℕ} (hp : PrimeByDivisors q) (h3 : ¬ 3 ∣ q) :
    (-1 : ZMod q) ≠ 2 := by
  intro he
  have hz : ((3 : ℕ) : ZMod q) = 0 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.cast_add, Nat.cast_one, Nat.cast_two, ← he,
      add_neg_cancel]
  have hd := (ZMod.natCast_eq_zero_iff 3 q).mp hz
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
  · exact Nat.ne_of_gt hp.1 h
  · omega

/-- The requested q carries the true dropped trace.  The auxiliary
component is fixed at 2, so that the combined element satisfies the
top equation while its dropped trace is still different from 2. -/
theorem synthetic (move : Natural T) (fixed : ∀ n j : ℕ, T n 2 j = 2)
    {q r P J : ℕ} (co : q.Coprime r) (x : ZMod q)
    (top : T q x P = 2) (drop : T q x J ≠ 2) :
    ∃ y : ZMod (q * r), T (q * r) y P = 2 ∧ T (q * r) y J ≠ 2 := by
  let c := ZMod.chineseRemainder co
  let f := (RingHom.fst (ZMod q) (ZMod r)).comp c.toRingHom
  let g := (RingHom.snd (ZMod q) (ZMod r)).comp c.toRingHom
  let y := c.symm (x, 2)
  have hx : f y = x := by
    change (c (c.symm (x, 2))).1 = x
    rw [c.apply_symm_apply]
  have ht : g y = 2 := by
    change (c (c.symm (x, 2))).2 = 2
    rw [c.apply_symm_apply]
  have f2 : f 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  have g2 : g 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  refine ⟨y, ?_, ?_⟩
  · apply c.injective
    apply Prod.ext
    · change f (T (q * r) y P) = f 2
      rw [move f y P, hx, top, f2]
    · change g (T (q * r) y P) = g 2
      rw [move g y P, ht, fixed r P, g2]
  · intro he
    apply drop
    rw [← hx, ← move f y J, he, f2]

/-- No sign on n is assumed.  Existence of a relevant order on the
artificial modulus is enough, since its auxiliary divisors are all quiet. -/
theorem universal (move : Natural T) (fixed : ∀ n j : ℕ, T n 2 j = 2)
    (compose : ∀ (n : ℕ) (x : ZMod n) (j : ℕ), T n (T n x j) 3 = T n x (j * 3))
    (cube : ∀ n : ℕ, T n (-1) 3 = 2) (extract : Extract T)
    {n e : ℕ} (odd : ¬ 2 ∣ n) (safe : ¬ 3 ∣ n)
    (x : ZMod n) (check : T n x (3 ^ e) = -1) : Local (3 ^ (e + 1)) n := by
  intro q hp hqn
  have ho : ¬ 2 ∣ q := fun h => odd (Nat.dvd_trans h hqn)
  have h3 : ¬ 3 ∣ q := fun h => safe (Nat.dvd_trans h hqn)
  let f := ZMod.castHom hqn (ZMod q)
  have hx : T q (f x) (3 ^ e) = -1 := by
    rw [← move f x, check, map_neg, map_one]
  have ht : T q (f x) (3 ^ (e + 1)) = 2 := by
    rw [Nat.pow_succ, ← compose, hx, cube]
  have hd : T q (f x) (3 ^ e) ≠ 2 := by
    rw [hx]
    exact distinct hp h3
  apply QuietCrt.transfer hp ho h3
  intro r hr hro co take
  obtain ⟨y, top, drop⟩ := synthetic T move fixed co (f x) ht hd
  have big : 1 < q * r := by
    have hl := Nat.mul_le_mul hp.1 hr
    omega
  have oddq : Odd q := Nat.odd_iff.mpr (by omega)
  have oddr : Odd r := Nat.odd_iff.mpr (by omega)
  have valid : ∀ j ∈ [3 ^ e], j ∣ 3 ^ (e + 1) := by
    intro j hj
    rw [List.mem_singleton] at hj
    rw [hj, Nat.pow_succ]
    exact Nat.dvd_mul_right _ _
  have ne : ([3 ^ e].map (fun j => T (q * r) y j - 2)).prod ≠ 0 := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      using (sub_ne_zero.mpr drop)
  obtain ⟨p, E, pp, pd, ed, sign, low⟩ :=
    extract big (oddq.mul oddr) take y top [3 ^ e] valid ne
  exact ⟨p, E, Nat.prime_def.mp pp, pd, ed, sign, low _ (List.mem_singleton.mpr rfl)⟩

/-- Full integer implication under exactly the displayed trace interfaces.
This statement contains neither a production algorithm nor a clock. -/
theorem certify (move : Natural T) (fixed : ∀ n j : ℕ, T n 2 j = 2)
    (compose : ∀ (n : ℕ) (x : ZMod n) (j : ℕ), T n (T n x j) 3 = T n x (j * 3))
    (cube : ∀ n : ℕ, T n (-1) 3 = 2) (extract : Extract T)
    {n b e : ℕ} (big : 1 < n) (odd : ¬ 2 ∣ n) (safe : ¬ 3 ∣ n)
    (size : n < 2 ^ b) (budget : 53 * b ≤ 168 * (e + 1))
    (x : ZMod n) (check : T n x (3 ^ e) = -1) :
    n.Prime ∧ Signed (3 ^ (e + 1)) n := by
  have hl := universal T move fixed compose cube extract odd safe x check
  have hm : ¬ 2 ∣ 3 ^ (e + 1) := by
    intro h
    have h0 := Nat.mod_eq_zero_of_dvd h
    rw [Nat.pow_mod, show 3 % 2 = 1 by decide, Nat.one_pow] at h0
    omega
  have hs := Nat.lt_of_lt_of_le size (ternary_budget budget)
  have h := (local_iff big odd hm hs).mp hl
  exact ⟨Nat.prime_def.mpr h.1, h.2⟩

end BitRace.EF.TraceCrt

import Init

/-!
# Threshold summaries and quotient selection for a folded Probe entry

For a bit of the difference 32 x - q n, the signed digit is in [-31,32].
A six-bit leading block followed by arbitrarily many lower digits can be
summarized by only two numbers: a base carry and a single cut point.
This file proves the integer interface, not a compiled table, stack layout,
or global time guarantee. The two operands satisfy x < n < 2 x.
-/

namespace BitRace.Replay.ProbeCarry

def Carry (c : Int) : Prop := -31 ≤ c ∧ c ≤ 31

def Digit (d : Int) : Prop := -31 ≤ d ∧ d ≤ 32

def Valid (a t : Int) : Prop :=
  Carry a ∧ -30 ≤ t ∧ t ≤ 32 ∧ (a = 31 → t = 32)

def value (a t c : Int) : Int := if t ≤ c then a + 1 else a

def lower (a t : Int) : Int := if t ≤ -31 then a + 1 else a

def cap (t : Int) : Int := if t ≤ -31 ∨ 31 < t then 32 else t

def pack (a t : Int) : Int := (a + 31) * 63 + (t + 30)

/-- No table of 63 arbitrary function values is needed. -/
theorem pack_bounds {a t : Int} (h : Valid a t) :
    0 ≤ pack a t ∧ pack a t < 3969 := by
  unfold Valid Carry at h
  unfold pack
  omega

theorem pack_injective {a t b u : Int} (h : Valid a t) (g : Valid b u)
    (eq : pack a t = pack b u) : a = b ∧ t = u := by
  unfold Valid Carry at h g
  unfold pack at eq
  omega

theorem emit {a t c : Int} (h : Valid a t) (hc : Carry c) :
    Carry (value a t c) := by
  unfold Valid Carry at h
  unfold Carry at hc
  unfold Carry value
  split <;> omega

theorem bounded_digit {x n q : Int} (hx : 0 ≤ x ∧ x ≤ 1)
    (hn : 0 ≤ n ∧ n ≤ 1) (hq : 16 ≤ q ∧ q ≤ 31) :
    Digit (32 * x - q * n) := by
  have lo := Int.mul_nonneg (show 0 ≤ q by omega) hn.1
  have hi := Int.mul_le_mul_of_nonneg_right hq.2 hn.1
  unfold Digit
  omega

theorem carry_step {c d : Int} (hc : Carry c) (hd : Digit d) :
    Carry ((c + d) / 2) := by
  unfold Carry at hc ⊢
  unfold Digit at hd
  omega

/-- A too-low threshold becomes a constant increment, a too-high one a
constant base. Neither case may be implemented by a wrapping index. -/
theorem cap_spec (a t : Int) {c : Int} (hc : Carry c) :
    value (lower a t) (cap t) c = value a t c := by
  unfold Carry at hc
  unfold value lower cap
  by_cases h : t ≤ -31
  · rw [ite_eq_left h, ite_eq_left (show t ≤ -31 ∨ 31 < t from Or.inl h)]
    rw [ite_eq_right (show ¬ (32 : Int) ≤ c by omega), ite_eq_left (show t ≤ c by omega)]
  · rw [ite_eq_right h]
    by_cases g : 31 < t
    · rw [ite_eq_left (show t ≤ -31 ∨ 31 < t from Or.inr g)]
      rw [ite_eq_right (show ¬ (32 : Int) ≤ c by omega), ite_eq_right (show ¬ t ≤ c by omega)]
    · rw [ite_eq_right (show ¬ (t ≤ -31 ∨ 31 < t) by omega)]

theorem cap_valid {a t : Int} (ha : Carry a) (ht : a = 31 → 31 < t) :
    Valid (lower a t) (cap t) := by
  unfold Carry at ha
  unfold Valid Carry lower cap
  by_cases h : t ≤ -31
  · rw [ite_eq_left h, ite_eq_left (show t ≤ -31 ∨ 31 < t from Or.inl h)]
    omega
  · rw [ite_eq_right h]
    split <;> omega

theorem six_bounds {x n q : Int} (hx : 0 ≤ x ∧ x ≤ 63)
    (hn : 0 ≤ n ∧ n ≤ 63) (hq : 16 ≤ q ∧ q ≤ 31) :
    -1953 ≤ 32 * x - q * n ∧ 32 * x - q * n ≤ 2016 := by
  have lo := Int.mul_nonneg (show 0 ≤ q by omega) hn.1
  have hi := Int.mul_le_mul_of_nonneg_right hq.2 hn.1
  omega

def base (u : Int) : Int := (u - 31) / 64

def cut (u : Int) : Int := 64 * (base u + 1) - u

/-- Exactly the six-bit prefix; the lower end -31 gives the smallest
possible outgoing carry. -/
theorem six_valid {u : Int} (hu : -1953 ≤ u ∧ u ≤ 2016) :
    Valid (base u) (cap (cut u)) := by
  have hb : Carry (base u) := by unfold Carry base; omega
  have ht : base u = 31 → 31 < cut u := by unfold cut base; omega
  have hh : ¬ cut u ≤ -31 := by unfold cut base; omega
  have h := cap_valid hb ht
  rw [lower, ite_eq_right hh] at h
  exact h

theorem six_spec (u : Int) {c : Int} (hc : Carry c) :
    value (base u) (cap (cut u)) c = (c + u) / 64 := by
  have hh : ¬ cut u ≤ -31 := by unfold cut base; omega
  have h := cap_spec (base u) (cut u) hc
  rw [lower, ite_eq_right hh] at h
  rw [h]
  unfold Carry at hc
  unfold value cut base
  split <;> omega

theorem grow {a t d : Int} (h : Valid a t) (hd : Digit d) :
    Valid (lower a (2 * t - d)) (cap (2 * t - d)) := by
  apply cap_valid h.1
  unfold Valid at h
  unfold Digit at hd
  omega

theorem grow_spec (a t d : Int) {c : Int} (hc : Carry c) :
    value (lower a (2 * t - d)) (cap (2 * t - d)) c =
      value a t ((c + d) / 2) := by
  rw [cap_spec a (2 * t - d) hc]
  unfold value
  have h : 2 * t - d ≤ c ↔ t ≤ (c + d) / 2 := by omega
  simp only [h]

/-- ds lists the remaining digits low first. The recursive result for the
higher block is exactly what is available when scanning high to low. -/
def scan (u : Int) : List Int → Int × Int
  | [] => (base u, cap (cut u))
  | d :: ds =>
      let s := scan u ds
      (lower s.1 (2 * s.2 - d), cap (2 * s.2 - d))

def amount (u : Int) : List Int → Int
  | [] => u
  | d :: ds => d + 2 * amount u ds

def span : List Int → Int
  | [] => 64
  | _ :: ds => 2 * span ds

/-- Exact carry for an arbitrary number of further digits, not only a
bounded test of the first few updates. -/
theorem scan_spec {u : Int} (hu : -1953 ≤ u ∧ u ≤ 2016)
    (ds : List Int) (hd : ∀ d ∈ ds, Digit d) :
    Valid (scan u ds).1 (scan u ds).2 ∧
      ∀ c : Int, Carry c →
        value (scan u ds).1 (scan u ds).2 c = (c + amount u ds) / span ds := by
  induction ds with
  | nil => exact ⟨six_valid hu, fun _ hc => six_spec u hc⟩
  | cons d ds ih =>
    have hd0 := hd d (List.mem_cons.mpr (Or.inl rfl))
    have h := ih (fun z hz => hd z (List.mem_cons.mpr (Or.inr hz)))
    refine ⟨grow h.1 hd0, ?_⟩
    intro c hc
    change value (lower (scan u ds).1 (2 * (scan u ds).2 - d))
      (cap (2 * (scan u ds).2 - d)) c =
        (c + (d + 2 * amount u ds)) / (2 * span ds)
    rw [grow_spec _ _ _ hc, h.2 _ (carry_step hc hd0)]
    rw [← Int.ediv_ediv_of_nonneg (show (0 : Int) ≤ 2 by decide)]
    rw [← Int.add_assoc, Int.mul_comm 2 (amount u ds),
      Int.add_mul_ediv_right _ _ (show (2 : Int) ≠ 0 by decide)]

/-- Adjacent signed bands compose by ordinary Euclidean division. -/
theorem join {p : Int} (hp : 0 < p) (t c u v : Int) :
    ((c + u) / p + v) / t = (c + u + v * p) / (p * t) := by
  rw [← Int.ediv_ediv_of_nonneg (Int.le_of_lt hp),
    Int.add_mul_ediv_right _ _ (show p ≠ 0 by omega)]

/-- The all-one lowest band (the shorter bands use their actual modulus). -/
theorem ones {p q : Int} (hp : 32 ≤ p) (hq : 16 ≤ q ∧ q ≤ 31) :
    (-q * (p - 1)) / p = -q := by
  apply (Int.ediv_eq_iff_of_pos (show 0 < p by omega)).mpr
  rw [Int.mul_sub, Int.mul_one]
  omega

/-- When the fourth band is empty the alternative leading seed is at the
top of band two. Its contribution is 16 whole bands. -/
theorem seed_carry {p : Int} (hp : 0 < p) (u : Int) :
    (u + 16 * p) / p = u / p + 16 :=
  Int.add_mul_ediv_right _ _ (by omega)

def Wins (n x w q : Int) : Prop :=
  (16 ≤ q ∧ q ≤ 31) ∧ 0 ≤ (32 * x - q * n) / w ∧
    ∀ k : Int, 16 ≤ k → k ≤ 31 → 0 ≤ (32 * x - k * n) / w → k ≤ q

theorem wins_iff {n x w : Int} (hx : x < n) (hn : n < 2 * x)
    (hw : 0 < w) (q : Int) : Wins n x w q ↔ q = (32 * x) / n := by
  have hp : 0 < n := by omega
  have can : ∀ k : Int, 0 ≤ (32 * x - k * n) / w ↔ k ≤ (32 * x) / n := by
    intro k
    rw [Int.ediv_nonneg_iff_of_pos hw, Int.le_ediv_iff_mul_le hp]
    omega
  have lo : 16 ≤ (32 * x) / n := Int.le_ediv_of_mul_le hp (by omega)
  have hi : (32 * x) / n < 32 := Int.ediv_lt_of_lt_mul hp (by omega)
  constructor
  · intro h
    have upper := (can q).mp h.2.1
    have lowerBound := h.2.2 _ lo (by omega) ((can _).mpr (Int.le_refl _))
    omega
  · intro h
    exact ⟨⟨by omega, by omega⟩, (can q).mpr (by omega), fun k _ _ hk =>
      Int.le_trans ((can k).mp hk) (by omega)⟩

/-- Exactly one quotient survives, its terminal carry is zero, and the
written remainder is in the canonical range. -/
theorem unique_winner {n x w : Int} (hx : x < n) (hn : n < 2 * x)
    (hw : n < w) :
    ∃ q : Int, Wins n x w q ∧ (∀ k : Int, Wins n x w k → k = q) ∧
      32 * x - q * n = (32 * x) % n ∧ 0 ≤ 32 * x - q * n ∧
      32 * x - q * n < n ∧ (32 * x - q * n) / w = 0 := by
  have hp : 0 < n := by omega
  have iffQ := wins_iff hx hn (show 0 < w by omega)
  refine ⟨(32 * x) / n, (iffQ _).mpr rfl, fun k h => (iffQ k).mp h, ?_⟩
  have e := Int.ediv_mul_add_emod (32 * x) n
  have lo := Int.emod_nonneg (32 * x) (show n ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos (32 * x) hp
  exact ⟨by omega, by omega, by omega, Int.ediv_eq_zero_of_lt (by omega) (by omega)⟩

end BitRace.Replay.ProbeCarry

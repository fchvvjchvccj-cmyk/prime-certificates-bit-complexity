import BitRace.EF.FreeTrace

/-!
# A controlled transfer of verifier layers in the sparse cubic family

P=AD, A=2^a, D=2^d. If A ≥ 2D^6 and a ≥ 3, a free field
satisfying a−2 ladder steps suffices on n=P^3−P−1. In particular,
for j ≥ 3 one may transfer d=floor((j−1)/7) initial ladder steps
to the producer. Equality A=2D^6 is included. No release of a
machine time bound or guarantee of finding an old witness.
-/

namespace BitRace.EF.TraceShift

open BitRace.EF.FreeTrace

theorem gap {w i e : ℕ} (dvd : w ∣ 2 ^ e)
    (lo : 2 ^ i < w) (hi : w < 2 * 2 ^ i) : False := by
  obtain ⟨t, _, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  by_cases h : t ≤ i
  · have le := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    omega
  · have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show i + 1 ≤ t by omega)
    rw [Nat.pow_succ'] at le
    omega

/-- The first sign has A(D^3−ku)=u^2−Du+k, written over naturals. -/
theorem positive {A D u k : ℕ} (hd : 0 < D) (safe : 2 * D ^ 6 ≤ A)
    (hu : 0 < u) (hk : 0 < k)
    (eq : A * (k * u) + u * u + k = A * D ^ 3 + D * u) : False := by
  have d2 := Nat.pow_le_pow_right hd (show 2 ≤ 6 by decide)
  rw [Nat.pow_two] at d2
  have d3 := Nat.pow_le_pow_right hd (show 3 ≤ 6 by decide)
  have lower : D * u ≤ u * u + D * D := by
    rcases Nat.le_total D u with le | le
    · have := Nat.mul_le_mul_right u le
      omega
    · have := Nat.mul_le_mul_left D le
      omega
  have le : k * u ≤ D ^ 3 := by
    by_contra bad
    have b := Nat.mul_le_mul_left A (show D ^ 3 + 1 ≤ k * u by omega)
    rw [Nat.mul_add, Nat.mul_one] at b
    omega
  have uk := Nat.le_trans (Nat.le_mul_of_pos_left u hk) le
  have ku := Nat.le_trans (Nat.le_mul_of_pos_right k hu) le
  have sq : u * u ≤ D ^ 6 := by
    calc
      _ ≤ D ^ 3 * D ^ 3 := Nat.mul_le_mul uk uk
      _ = _ := by ring
  have du := Nat.mul_pos hd hu
  have exactK : k * u = D ^ 3 := by
    by_contra bad
    have b := Nat.mul_le_mul_left A (show k * u + 1 ≤ D ^ 3 by omega)
    rw [Nat.mul_add, Nat.mul_one] at b
    omega
  rw [exactK] at eq
  have z : u * u + k = D * u := by omega
  have small := Nat.le_of_mul_le_mul_right (show u * u ≤ D * u by omega) hu
  have low := Nat.mul_pos (Nat.mul_pos hu hu) hu
  have hi : u * u * u + D ^ 3 ≤ D ^ 3 := by
    calc
      _ = (u * u + k) * u := by rw [Nat.add_mul, exactK]
      _ = D * u * u := by rw [z]
      _ ≤ D * D * D := Nat.mul_le_mul (Nat.mul_le_mul_left D small) small
      _ = _ := by ring
  omega

/-- For the other sign bound h before using v^2+Dv−h > −A. -/
theorem negative {A D v h d : ℕ} (dyadic : D = 2 ^ d)
    (safe : 2 * D ^ 6 ≤ A) (hv : 0 < v) (hh : 0 < h)
    (eq : A * (h * v) + v * v + D * v = A * D ^ 3 + h) : False := by
  have hd : 0 < D := by rw [dyadic]; exact Nat.two_pow_pos d
  have d3 := Nat.pow_le_pow_right hd (show 3 ≤ 6 by decide)
  have high : D ^ 3 < A := by
    have : 0 < D ^ 6 := Nat.pow_pos_iff.mpr (Or.inl hd)
    omega
  have vv := Nat.mul_pos hv hv
  have hh' := Nat.le_mul_of_pos_right h hv
  have le : h * v ≤ D ^ 3 := by
    by_contra bad
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show D ^ 3 + 1 ≤ h * v by omega)
    have ge := Nat.le_mul_of_pos_left t (show 0 < A by omega)
    have ex : A * (h * v) = A * D ^ 3 + A + A * t := by rw [ht]; ring
    omega
  have vk := Nat.le_trans (Nat.le_mul_of_pos_left v hh) le
  have dk : D ≤ D ^ 3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hd (show 1 ≤ 3 by decide)
  have top : D ^ 3 * D ^ 3 = D ^ 6 := by ring
  have sq := Nat.mul_le_mul vk vk
  have cross := Nat.mul_le_mul dk vk
  have exactH : h * v = D ^ 3 := by
    by_contra bad
    have b := Nat.mul_le_mul_left A (show h * v + 1 ≤ D ^ 3 by omega)
    rw [Nat.mul_add, Nat.mul_one] at b
    omega
  rw [exactH] at eq
  have z : v * v + D * v = h := by omega
  have prod : v * v * (D + v) = D ^ 3 := by
    calc
      _ = (v * v + D * v) * v := by ring
      _ = _ := by rw [z, exactH]
  have small : v < D := by
    by_contra bad
    have ge : D ≤ v := by omega
    have bounds : D * D ≤ v * v := Nat.mul_le_mul ge ge
    have gt := Nat.mul_lt_mul_of_le_of_lt bounds (show D < D + v by omega) vv
    rw [show D * D * D = D ^ 3 by ring, prod] at gt
    omega
  have divides : D + v ∣ 2 ^ (d * 3) := by
    rw [Nat.pow_mul, ← dyadic, ← prod]
    exact Nat.dvd_mul_left _ _
  apply gap (i := d) divides
  · rw [← dyadic]
    omega
  · rw [← dyadic]
    omega

theorem same {A D u v a d : ℕ} (pa : A = 2 ^ a) (pd : D = 2 ^ d)
    (big : 8 ≤ A) (sum : v + D = u) (area : u * v = A * D ^ 3) : False := by
  have hd : 0 < D := by rw [pd]; exact Nat.two_pow_pos d
  have larger : D < v := by
    by_contra bad
    have left := Nat.mul_le_mul (show u ≤ 2 * D by omega) (show v ≤ D by omega)
    have right := Nat.mul_le_mul big (Nat.pow_le_pow_right hd (show 2 ≤ 3 by decide))
    have eq : 2 * D * D = 2 * D ^ 2 := by ring
    have : 0 < D ^ 2 := Nat.pow_pos_iff.mpr (Or.inl hd)
    omega
  have power : u * v = 2 ^ (a + d * 3) := by rw [area, pa, pd, Nat.pow_add, Nat.pow_mul]
  have du : u ∣ 2 ^ (a + d * 3) := by rw [← power]; exact Nat.dvd_mul_right _ _
  have dv : v ∣ 2 ^ (a + d * 3) := by rw [← power]; exact Nat.dvd_mul_left _ _
  obtain ⟨i, _, vi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  exact gap (i := i) du (by omega) (by omega)

theorem noPair {A D a d r s : ℕ} (pa : A = 2 ^ a) (pd : D = 2 ^ d)
    (big : 8 ≤ A) (safe : 2 * D ^ 6 ≤ A)
    (hr : 1 < r) (hs : 1 < s) (shape : r * s + A * D + 1 = (A * D) ^ 3)
    (dr : A ∣ r - 1) (ds : A ∣ s + 1) : False := by
  obtain ⟨u, eu⟩ := dr
  obtain ⟨v, ev⟩ := ds
  have er : A * u + 1 = r := by omega
  have hd : 0 < D := by rw [pd]; exact Nat.two_pow_pos d
  have hu : 0 < u := by
    by_contra bad
    rw [show u = 0 by omega, Nat.mul_zero] at eu
    omega
  have hv : 0 < v := by
    by_contra bad
    rw [show v = 0 by omega, Nat.mul_zero] at ev
    omega
  have eq : A * (u * v) + v + D = A * (A * D ^ 3) + u := by
    apply Nat.mul_left_cancel (show 0 < A by omega)
    calc
      _ = (A * u + 1) * (A * v) + A * D := by ring
      _ = r * (s + 1) + A * D := by rw [er, ← ev]
      _ = r * s + A * D + 1 + A * u := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ = _ := by rw [shape]; ring
  rcases Nat.lt_trichotomy (u * v) (A * D ^ 3) with lt | equal | gt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le lt.le
    have h : A * (A * D ^ 3) = A * (u * v) + A * k := by rw [hk, Nat.mul_add]
    have side : v + D = A * k + u := by omega
    apply positive (u := u) (k := k) hd safe hu (by omega)
    calc
      _ = (A * k + u) * u + k := by ring
      _ = (v + D) * u + k := by rw [side]
      _ = u * v + k + D * u := by ring
      _ = _ := by rw [← hk]
  · rw [equal] at eq
    exact same pa pd big (u := u) (v := v) (by omega) equal
  · obtain ⟨h, hh⟩ := Nat.exists_eq_add_of_le gt.le
    have ex : A * (u * v) = A * (A * D ^ 3) + A * h := by rw [hh, Nat.mul_add]
    have side : A * h + v + D = u := by omega
    apply negative (v := v) (h := h) pd safe hv (by omega)
    calc
      _ = (A * h + v + D) * v := by ring
      _ = _ := by rw [side, hh]

/-- No assumption about the origin of x. The sole large trace in the
verifier has only a−2 steps, even when d is positive. -/
theorem independent {a d n : ℕ} (big : 3 ≤ a) (safe : 6 * d + 1 ≤ a)
    (shape : n + 2 ^ (a + d) + 1 = (2 ^ (a + d)) ^ 3)
    (x : ZMod n) (hit : ladder x (a - 2) = 0) : n.Prime := by
  let A := 2 ^ a
  let D := 2 ^ d
  have size : 8 ≤ A := Nat.pow_le_pow_right (show 0 < 2 by decide) big
  have bound : 2 * D ^ 6 ≤ A := by
    change 2 * (2 ^ d) ^ 6 ≤ 2 ^ a
    rw [← Nat.pow_mul, ← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add] at shape
  change n + A * D + 1 = (A * D) ^ 3 at shape
  have total : A ∣ n + 1 := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right A D)).mp
    rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc, shape]
    rw [show 3 = (2 : ℕ) + 1 by decide, Nat.pow_succ]
    exact dvd_mul_of_dvd_right (Nat.dvd_mul_right A D) _
  have odd : 2 ∣ n + 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ a by omega)) total
  have pos : 1 < n := by
    have := Nat.le_of_dvd (Nat.succ_pos n) total
    omega
  obtain ⟨ℓ, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have large : 2 < ℓ := by
    have le := hp.two_le
    by_contra bad
    rw [show ℓ = 2 by omega] at hd
    omega
  let f := ZMod.castHom hd (ZMod ℓ)
  have branch := signs hp large (f x) (k := a - 2) (by rw [← transfer, hit, map_zero])
  rw [Nat.sub_add_cancel (show 2 ≤ a by omega)] at branch
  obtain ⟨m, eq⟩ := hd
  by_cases one : m = 1
  · rwa [eq, one, Nat.mul_one]
  have hm : 1 < m := by
    by_contra bad
    rw [show m = 0 by omega, Nat.mul_zero] at eq
    omega
  rw [eq] at total shape
  apply False.elim
  rcases branch with left | right
  · apply noPair (a := a) (d := d) rfl rfl size bound hp.one_lt hm shape left
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left left m)).mp
    rw [← Nat.add_assoc, ← Nat.add_one_mul, Nat.sub_add_cancel hp.pos]
    exact total
  · rw [Nat.mul_comm ℓ m] at shape
    refine noPair (a := a) (d := d) rfl rfl size bound hm hp.one_lt shape ?_ right
    apply (Nat.dvd_add_right total).mp
    rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel (show 1 ≤ m by omega),
      ← Nat.add_one_mul]
    exact dvd_mul_of_dvd_left right m

/-- The exact maximal transfer allowed by this sufficient bound. -/
def moved (j : ℕ) := (j - 1) / 7

theorem guarded {j n : ℕ} (big : 3 ≤ j)
    (shape : n + 2 ^ j + 1 = (2 ^ j) ^ 3)
    (x : ZMod n) (hit : ladder x (j - moved j - 2) = 0) : n.Prime := by
  have bound : 6 * moved j + 1 ≤ j - moved j := by unfold moved; omega
  have width : 3 ≤ j - moved j := by unfold moved; omega
  refine independent width bound ?_ x hit
  rwa [Nat.sub_add_cancel (show moved j ≤ j by omega)]

/-- If the original producer hands off x, it must now supply its d-th
double. The equality is unconditional and also preserves negative leaves. -/
theorem handoff {R : Type} [CommRing R] (x : R) {j d : ℕ} (fit : d + 2 ≤ j) :
    ladder (ladder x d) (j - d - 2) = ladder x (j - 2) := by
  have it (k : ℕ) : ladder (ladder x d) k = ladder x (d + k) := by
    induction k with
    | zero => rw [ladder, Nat.add_zero]
    | succ k ih =>
      calc
        _ = ladder (ladder x d) k ^ 2 - 2 := rfl
        _ = ladder x (d + k) ^ 2 - 2 := by rw [ih]
        _ = _ := rfl
  rw [it, show d + (j - d - 2) = j - 2 by omega]

end BitRace.EF.TraceShift

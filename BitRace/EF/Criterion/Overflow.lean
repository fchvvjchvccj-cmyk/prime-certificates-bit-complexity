import BitRace.EF.Criterion.ProductTime

/-!
在 n 列里检验完整的 n 列乘积。上一轮移出的 y 高位以及本轮顶端进位，
足够判定是否发生了溢出。即使高位丢弃后低位恰好相等也能拒绝。
-/

namespace BitRace.EF.Criterion.MulDigit

open Sweep

variable {K x y z t m a n : ℕ} {q : Control K}

private theorem shift_div (B : ℕ) (n d x : ℕ) (hd : d < B) :
    (d + B * x) / B ^ (n+1) = x / B ^ n := by
  rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hd, zero_add]

private theorem lower_div (B : ℕ) (hB : 0 < B) (n c t a y : ℕ) :
    (c + t % B ^ (n+1) + a * (y % B ^ (n+1))) / B =
      (c + t + a * y) / B - (t / B + a * (y / B)) + t / B % B ^ n + a * (y / B % B ^ n) := by
  have h : c + t + a * y = c + t % B + a * (y % B) + B * (t / B + a * (y / B)) := by
    linarith only [Nat.mod_add_div t B, congrArg (a * ·) (Nat.mod_add_div y B)]
  have h' : c + t % B ^ (n+1) + a * (y % B ^ (n+1)) =
      c + t % B + a * (y % B) + B * (t / B % B ^ n + a * (y / B % B ^ n)) := by
    rw [pow_succ', Nat.mod_mul (x := t), Nat.mod_mul (x := y)]
    ring
  rw [h, h', Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB, Nat.add_sub_cancel]
  ac_rfl

theorem carry_tail (e : Lane K ≃ Column (width K)) (n : ℕ)
    (hr : Ready x y m q.factor.val a K) (t z : ℕ) :
    let v := (walk (rule e) q (rows e n x y z t m)).1
    v.carry.val = (q.carry.val + t % (2 ^ K) ^ n + a * (y % (2 ^ K) ^ n)) / (2 ^ K) ^ n ∧
    v.prev.val = (q.prev.val + 2 ^ K * (y % (2 ^ K) ^ n)) / (2 ^ K) ^ n ∧
    (m < 2 ^ n → v.factor.val = a) := by
  induction n generalizing x y m q t z with
  | zero =>
    simp only [rows, walk, pow_zero, Nat.mod_one, Nat.div_one, Nat.mul_zero, add_zero, true_and]
    intro hm
    rcases hr with h | ⟨i, rfl, _⟩
    · exact h.2
    · exact (hm.not_ge (Nat.one_le_pow _ _ (by decide))).elim
  | succ n ih =>
    let c := tick q (lane K x y z t m)
    have h₀ : rule e q (e (lane K x y z t m)) = (c.1, e c.2) := by simp [rule, c]
    obtain ⟨_, hn, hq, _, _, _⟩ := tick_spec hr t z
    obtain ⟨hc, hp, hf⟩ := ih (q := c.1) hn (t / 2 ^ K) (z / 2 ^ K)
    simp only [rows, walk, h₀]
    refine ⟨?_, ?_, fun h => hf ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [← pow_succ]))⟩
    · rw [hc, pow_succ' (2 ^ K), ← Nat.div_div_eq_div_mul _ (2 ^ K) ((2 ^ K) ^ n),
        ← pow_succ', lower_div _ (by positivity), ← hq]
      change _ = (c.1.carry.val + _ + _ - _ + _ + _) / _
      congr 1
      omega
    · rw [hp, shift_div _ _ _ _ q.prev.isLt, pow_succ', Nat.mod_mul (x := y)]
      rfl

theorem overflow_iff {N : ℕ} (hp : 0 < N) (s a y : ℕ) :
    N ≤ s + a * y ↔ N ≤ s ∨ (N ≤ y ∧ a ≠ 0) ∨ (s % N + a * (y % N)) / N ≠ 0 := by
  rw [Nat.div_ne_zero_iff, and_iff_right hp.ne']
  constructor
  · intro h
    by_cases hs : N ≤ s
    · exact .inl hs
    right
    by_cases ha : a = 0
    · rw [ha, zero_mul, add_zero] at h
      contradiction
    by_cases hy : N ≤ y
    · exact .inl ⟨hy, ha⟩
    right
    rwa [Nat.mod_eq_of_lt (lt_of_not_ge hs), Nat.mod_eq_of_lt (lt_of_not_ge hy)]
  · rintro (hs | ⟨hy, ha⟩ | ht)
    · exact hs.trans (Nat.le_add_right _ _)
    · exact hy.trans ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha)).trans (Nat.le_add_left _ _))
    · exact ht.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))

theorem shifted_iff {N : ℕ} (hp : 0 < N) (K y : ℕ) :
    N ≤ 2 ^ K * y ↔ N ≤ y ∨ 2 ^ K * (y % N) / N ≠ 0 := by
  simpa [hp.not_ge, show 2 ^ K ≠ 0 by positivity, or_comm] using overflow_iff hp 0 (2 ^ K) y

/-- 失去的 y 高位和乘积溢出各由一个粘滞位记录。 -/
abbrev Guard (K : ℕ) := Control K × Bool × Bool

def watch (e : Lane K ≃ Column (width K)) : Rule (Guard K) (width K) :=
  fun g c => let v := rule e g.1 c; ((v.1,g.2),v.2)

theorem watched (e : Lane K ≃ Column (width K)) (g : Guard K) (cs : List (Column (width K))) :
    walk (watch e) g cs = let v := walk (rule e) g.1 cs; ((v.1,g.2),v.2) := by
  induction cs generalizing g with
  | nil => rfl
  | cons c cs ih =>
    simp only [walk, ih]
    rfl

def lost (g : Guard K) : Bool := g.2.1 || decide (g.1.prev.val ≠ 0)

def excess (g : Guard K) : Bool :=
  g.2.2 || ((g.2.1 && decide (g.1.factor.val ≠ 0)) || decide (g.1.carry.val ≠ 0))

def reset (g : Guard K) : Guard K := (init K, lost g, excess g)

def guardAt (K n x y i : ℕ) : Guard K :=
  (init K, decide ((2 ^ K) ^ n ≤ (2 ^ K) ^ i * y),
    decide ((2 ^ K) ^ n ≤ x % (2 ^ K) ^ i * y))

theorem backup (e : Lane K ≃ Column (width K)) (x y z : ℕ) {i : ℕ} (hi : i < n) :
    let v := walk (watch e) (guardAt K n x y i) (frame e n x y z i)
    v.2 = frame e n x y z (i + 1) ∧
    (v.1.1.mark = true ↔ i + 1 = n) ∧
    (v.1.1.agree = true ↔ x % (2 ^ K) ^ (i+1) * y % (2 ^ K) ^ n = z % (2 ^ K) ^ n) ∧
    reset v.1 = guardAt K n x y (i + 1) := by
  have hr : Ready x ((2 ^ K) ^ i * y) (2 ^ i) (init K).factor.val (x / (2 ^ K) ^ i % 2 ^ K) K :=
    .inr ⟨i,rfl,dvd_mul_right _ _,rfl⟩
  obtain ⟨hc, hp, ha⟩ := carry_tail e n hr (x % (2 ^ K) ^ i * y) z
  have hv := ha (Nat.pow_lt_pow_right (by decide) hi)
  have hN : 0 < (2 ^ K) ^ n := by positivity
  obtain ⟨h₁,h₂,h₃⟩ := round_spec e x y z hi
  dsimp only
  rw [watched]
  refine ⟨h₁,h₂,h₃, ?_⟩
  simp only [guardAt, reset, lost, excess, frame, hc, hp, hv, Prod.mk.injEq,
    true_and]
  constructor <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, init, Fin.val_zero, zero_add]
  · rw [pow_succ' (2 ^ K) i, mul_assoc]
    exact (shifted_iff hN K _).symm
  · have he : x % (2 ^ K) ^ (i + 1) * y =
        x % (2 ^ K) ^ i * y + x / (2 ^ K) ^ i % 2 ^ K * ((2 ^ K) ^ i * y) := by
        rw [Nat.mod_pow_succ]; ring
    rw [he]
    exact (overflow_iff hN _ _ _).symm

end BitRace.EF.Criterion.MulDigit

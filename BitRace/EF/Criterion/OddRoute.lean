import BitRace.EF.Criterion.Compact
import BitRace.EF.Criterion.OddCredit

/-!
把大素因子、两字抽样、短包与首位已读的奇数后端接在一起。
其余输入保留后端证明义务。这里没有假定 p−1 必有这样的大素因子。
-/
namespace BitRace.EF.Criterion.OddCredit

open BitRace.Replay Window

variable {S : Type} {k p q u m : ℕ} {T : Tree}

def choices (b : ℕ) := 3 * Sampler.halfDigits b

def width (k b : ℕ) := Seeds.seedWidth k (2 * choices b)

def Source (k p q u : ℕ) : Prop :=
  q.Prime ∧ p = q * u + 1 ∧ (2 ^ scale k p.size) ^ (k + 2) ≤ q

/-- 后端应自己确定、取得、认证 q，并在每个能给出合格见证的首命中上成功。 -/
def Routes (T : Tree) (k p q u : ℕ) : Prop :=
  let s := choices p.size
  let w := width k p.size
  ∀ (o : Sampler.Coins s w) (i : ℕ), Sampler.First s w o i →
    Evidence p q 0 u (Sampler.entry s w i o ^ u % p) k (scale k p.size) →
      T.accept (Sampler.tape s w o) = true

theorem source_profit (hk : 2 ≤ k) (hp : p.Prime) (h : Source k p q u)
    (hr : 2 * k.size + 20 ≤ Sampler.halfDigits p.size)
    (ht : Fast T p.size) (hl : Short T p.size) (hrun : Routes T k p q u) :
    1 < Tree.credit (CM.U p.size) T := by
  obtain ⟨hq, hu, hf⟩ := h
  obtain ⟨hb, hz, hz', hb', hw, _, herr, _⟩ := Sampler.thresholds hk rfl hr
  have hn := scale_fits hk p
  let s := choices p.size
  let w := width k p.size
  have hs : 0 < s := by unfold s choices; omega
  have hx := Sampler.failure_count (w := w) hk hs hz hp hb' (scale_bounds hk p.size).2
    hn hf hu rfl
  have hrate : (6 * (w : ℚ) + 12) / 2 ^ s ≤ 1 / (2 * (p.size : ℚ)) := by
    have : 0 < (p.size : ℚ) := by exact_mod_cast (show 0 < p.size by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast herr
  refine near_limit hb ht hl ((sub_le_sub_left hrate 1).trans (mass_lower hx ?_).le)
  intro o ho
  obtain ⟨i, hi, he⟩ := Sampler.first_works hp hq hu (Nat.lt_size.mp hw) ho
  refine hrun o i hi ⟨hq, by simpa using hu, power_of_exact hq hp.one_lt ?_, ?_⟩
  · rw [pow_one]
    exact he
  · simpa only [Nat.zero_add, pow_one] using screen_complete hk hz' hn hf hu hp

theorem enough (h : 2 ^ (4 * k.size + 40) ≤ p.size) :
    2 * k.size + 20 ≤ Sampler.halfDigits p.size := by
  have := Nat.lt_size.mpr h
  unfold Sampler.halfDigits
  omega

def Backed (n k : ℕ) : Prop := ∃ q r u y z, Evidence n q r u y k z

theorem backed_prime {n : ℕ} (h : Backed n k) : n.Prime := by
  obtain ⟨_, _, _, _, _, he⟩ := h
  exact evidence_sound he

/-- 允许实现只选择一部分可用的 q，或在小输入、光滑数等情形选择其他判据。
    take 描述程序实际走的分支，不要求递归分解全部输入。 -/
theorem odd_frozen [Fintype S] (P : OddPlan S) (take : ℕ → Prop)
    (hk : 2 ≤ k) (hm : 65 ≤ m) (hlarge : 2 ^ (4 * k.size + 40) ≤ m)
    (safe : ∀ n : ℕ, n % 2 = 1 → ∀ z, (P.tree n).accept z = true →
      ((take n → Backed n k) ∧ (¬ take n → n.Prime)) ∧ 0 < z.length ∧
        (n.size < m → z.length ≤ budget n.size))
    (small : ∀ n : ℕ, n % 2 = 1 → n.size < m → n.Prime → ∃ z, (P.tree n).accept z = true)
    (reject : ∀ n : ℕ, n % 2 = 1 → m ≤ n.size → ∀ c : Bits, c.length ≤ budget n.size →
      (P.tree n).accept c = false → (P.tree n).time c + 2 < CM.V n.size)
    (route : ∀ p : ℕ, p % 2 = 1 → m ≤ p.size → p.Prime → take p →
      Short (P.tree p) p.size ∧ ∃ q u, Source k p q u ∧ Routes (P.tree p) k p q u)
    (other : ∀ p : ℕ, p % 2 = 1 → m ≤ p.size → p.Prime → ¬ take p →
      1 < Tree.credit (CM.U p.size) (P.tree p)) : D3.Frozen := by
  refine P.frozen hm ?_ small reject ?_
  · intro n ho z ha
    obtain ⟨h, hl⟩ := safe n ho z ha
    refine ⟨?_,hl⟩
    by_cases ht : take n
    · exact backed_prime (h.1 ht)
    · exact h.2 ht
  · intro p ho hs hp
    by_cases h : take p
    · obtain ⟨hl, q, u, hq, hr⟩ := route p ho hs hp h
      exact source_profit hk hp hq (enough (hlarge.trans hs))
        ((reject_iff (hm.trans hs)).mp (reject p ho hs)) hl hr
    · exact other p ho hs hp h

end BitRace.EF.Criterion.OddCredit

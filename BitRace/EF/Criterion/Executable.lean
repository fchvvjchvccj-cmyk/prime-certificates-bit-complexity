import BitRace.EF.Criterion.Decision
import BitRace.EF.Criterion.Universal

/-! 以可执行的逐字判断替代抽象的好字集合。这里只约束输出与时钟，
    任何精确等价的实现都可替换试除版。 -/

namespace BitRace.EF.Criterion.LargeOrder

open Finset BitRace.Replay

variable {S : Type} {n p b w m : ℕ}

def rejected (n w : ℕ) : Finset (Word w) :=
  univ.filter fun i : Word w => test n (i.val+1) = false

theorem rejected_eq : rejected n w = misses n w := by
  classical
  ext i
  simp only [rejected, misses, mem_filter, Bool.eq_false_iff, ne_eq, test_iff]

theorem failure_rate (hp : p.Prime) (hb : 512 ≤ p.size) :
    (rejected p (width p.size)).card * (8 * p.size) ≤ 2 ^ width p.size := by
  rw [rejected_eq]
  exact uniform_miss hp (widths hb).2.1 (widths hb).2.2

theorem exists_word (hp : p.Prime) (hb : 512 ≤ p.size) :
    ∃ i : Word (width p.size), test p (i.val+1) = true := by
  by_contra! hc
  have he : rejected p (width p.size) = univ := by
    ext i
    simp [rejected,hc i]
  have h := failure_rate hp hb
  rw [he,card_univ,Fintype.card_fin] at h
  have := Nat.le_of_mul_le_mul_left (show 2 ^ width p.size * (8*p.size) ≤
    2 ^ width p.size * 1 by simpa only [mul_one] using h) (by positivity)
  omega

theorem prime_iff_word (hb : 512 ≤ n.size) :
    n.Prime ↔ ∃ i : Word (width n.size), test n (i.val+1) = true :=
  ⟨fun hp => exists_word hp hb, fun ⟨_,h⟩ => sound (test_iff.mp h)⟩

/-- 完全去除单独的 F 前提。要求真实后端在所有输入上实现同一套逐字判据，
    并在不匹配该编码的证书上拒绝。 -/
theorem frozen [Fintype S] (P : OddPlan S) (hm : 512 ≤ m)
    (small : ∀ n : ℕ, n % 2 = 1 → n.size < m →
      (n.Prime → ∃ z, (P.tree n).accept z = true) ∧
      ∀ z, (P.tree n).accept z = true → n.Prime ∧ 0 < z.length ∧ z.length ≤ budget n.size)
    (spec : ∀ n : ℕ, n % 2 = 1 → m ≤ n.size → ∀ z,
      (P.tree n).accept z = true ↔
        ∃ i : Word (width n.size), z = tape (width n.size) i ∧ test n (i.val+1) = true)
    (reject : ∀ n : ℕ, n % 2 = 1 → m ≤ n.size → ∀ c : Bits, c.length ≤ budget n.size →
      (P.tree n).accept c = false → (P.tree n).time c + 2 < CM.V n.size) :
    D3.Frozen := by
  refine universal_frozen P hm small ?_ ?_ reject
  · intro n ho hl z ha
    obtain ⟨i,rfl,h⟩ := (spec n ho hl z).mp ha
    refine ⟨?_,_,test_iff.mp h⟩
    rw [length,width]
    omega
  · intro n ho hl _ i hi
    exact (spec n ho hl _).mpr ⟨i,rfl,test_iff.mpr hi⟩

/-- 一般合成阶不能把全部 gcd 条件改成非平凡性。561 模 80 余一，
    底数 5 的阶为 80，两个不同素因子的降幂都不是 1，但输入是合数。 -/
theorem keep_gcd :
    ¬ Nat.Prime 561 ∧ 561 = 80*7+1 ∧ 561 < 80^2 ∧
    5^80 ≡ 1 [MOD 561] ∧ (∀ q ∈ Nat.primeFactors 80, ¬ 5^(80/q) ≡ 1 [MOD 561]) ∧
    (∀ j, ¬ Composite.Hit 80 7 j) ∧ ¬ Nat.Coprime 561 (5^40-1) := by
  have hF : Nat.primeFactors 80 = {2,5} := by
    rw [show 80 = 2^4 * 5 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Nat.Prime.primeFactors (by decide)]
    decide
  refine ⟨by norm_num, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · intro q hq
    rw [hF, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide
  · intro j h
    have := h.1
    omega

end BitRace.EF.Criterion.LargeOrder

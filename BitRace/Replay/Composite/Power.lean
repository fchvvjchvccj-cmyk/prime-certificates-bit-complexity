import BitRace.Replay.Composite.Structure
import BitRace.EF.Criterion.Witness

/-!
E0a 与 E3 共用的无 gcd 充分判据。只需要两个各自单独导入 Mathlib 的模块。
命中判别式可立即拒绝。未命中时，仍须认证 q 的素性和实际阶见证。
-/

namespace BitRace.Replay.Composite

open BitRace.EF.Criterion

variable {n q r u y k R : ℕ}

/-- 若 n 是合数，则一个素数幂阶见证保证存在真因子，允许据此使用 cubic。 -/
theorem visible_power (hq : q.Prime) (hu : n = q ^ (r + 1) * u + 1)
    (hw : PowerWitness n q r y) (hc : ¬ n.Prime) : Visible n (q ^ (r + 1)) :=
  visible_of_order hc (by have := hw.1; have := hw.2.1; omega) (visible_order hq hu hw)

/-- 整数立方门槛下，只查一次判别式，无须做 gcd 或生成格基。 -/
theorem cubic_power (hq : q.Prime) (hu : n = q ^ (r + 1) * u + 1)
    (hn : n < (q ^ (r + 1)) ^ 3)
    (hw : PowerWitness n q r y) (miss : ¬ Hit (q ^ (r + 1)) u 0) : n.Prime := by
  by_contra hc
  exact miss ((cubic (pow_pos hq.pos _) hu hn).mp (visible_power hq hu hw hc))

/-- 已有阶见证时，判别式精确识别合数。 -/
theorem cubic_power_iff (hq : q.Prime) (hu : n = q ^ (r + 1) * u + 1)
    (hn : n < (q ^ (r + 1)) ^ 3) (hw : PowerWitness n q r y) :
    n.Prime ↔ ¬ Hit (q ^ (r + 1)) u 0 :=
  ⟨fun hp hh => (hit_sound (pow_pos hq.pos _) hu hh).2 hp, cubic_power hq hu hn hw⟩

/-- E0a 的 k≤6 全部可转用单判别式。 -/
theorem scale_power (hq : q.Prime) (hu : n = q ^ (r + 1) * u + 1)
    (hr : 1 ≤ R) (hk : k ≤ 6) (hn : n < R ^ (4 * k)) (hf : R ^ (k + 2) ≤ q ^ (r + 1))
    (hw : PowerWitness n q r y) (miss : ¬ Hit (q ^ (r + 1)) u 0) : n.Prime :=
  cubic_power hq hu (scale_cubic hr hk hn hf) hw miss

/-- k>6 时，先做两个判别式，只剩原来的前 k−6 段。 -/
theorem prefix_power (hq : q.Prime) (hu : n = q ^ (r + 1) * u + 1)
    (hk : 6 ≤ k) (hn : n < R ^ (4 * k)) (hf : R ^ (k + 2) ≤ q ^ (r + 1))
    (hw : PowerWitness n q r y) (m₀ : ¬ Hit (q ^ (r + 1)) u 0)
    (m₁ : ¬ Hit (q ^ (r + 1)) u 1)
    (test : ∀ x, 0 < x → x < R ^ (k - 6) → q ^ (r + 1) * x + 1 ∣ n →
      q ^ (r + 1) * x + 1 < n → False) : n.Prime := by
  by_contra hc
  have h := two_carries (pow_pos hq.pos _) hu (scale_prefix hk hn hf) (visible_power hq hu hw hc)
  obtain ⟨x, hx, h₁, hd, h₂⟩ := (h.resolve_left m₀).resolve_left m₁
  exact test x hx h₁ hd h₂

end BitRace.Replay.Composite

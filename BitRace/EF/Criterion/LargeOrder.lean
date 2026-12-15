import BitRace.EF.Criterion.Order
import BitRace.Replay.Composite.Structure

/-!
不要求某个大素因子。让精确阶随实际底数变化，所有不同素因子的条件
可以汇总成一次互素性检查。用一个判别式处理整个立方区间。
-/

namespace BitRace.EF.Criterion.LargeOrder

open Finset BitRace.Replay.Composite

variable {n p a F u d T : ℕ}

def Check (n F a : ℕ) : Prop :=
  0 < a ∧ a < n ∧ a ^ F ≡ 1 [MOD n] ∧
    n.Coprime (∏ q ∈ F.primeFactors, (a ^ (F / q) - 1))

theorem check_iff : Check n F a ↔ ExactOrder n F a := by
  unfold Check ExactOrder
  rw [Nat.coprime_prod_right_iff]

def Pass (n a : ℕ) : Prop :=
  ∃ F u : ℕ, n = F*u + 1 ∧ n < F ^ 3 ∧ Check n F a ∧ ¬ Hit F u 0

theorem sound (h : Pass n a) : n.Prime := by
  obtain ⟨F,u,hu,hc,he,hh⟩ := h
  have h₁ := he.1
  have h₂ := he.2.1
  have hF : 0 < F := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hc
  by_contra hn
  exact hh ((cubic hF hu hc).mp (visible_of_forced (by omega) hn (exact_forces hF (check_iff.mp he))))

/-- 素数上所用的阶是这个实际底数的阶，无需预先固定大素因子或原根。 -/
theorem complete (hp : p.Prime) {g : (ZMod p)ˣ} (hg : p < orderOf g ^ 3) :
    Pass p (g : ZMod p).val := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : orderOf g ∣ p - 1 := by
    have h := orderOf_dvd_card (x := g)
    rwa [ZMod.card_units] at h
  obtain ⟨u, hu⟩ := hd
  have h : p = orderOf g * u + 1 := by have := hp.two_le; omega
  exact ⟨_,u,h,hg,check_iff.mpr (exact_of_unit hp (orderOf_pos _) rfl),
    fun hh => (hit_sound (orderOf_pos _) h hh).2 hp⟩

theorem order_at_prime (hp : p.Prime) (he : Check p F a) (hf : 0 < F) :
    orderOf (a : ZMod p) = F := by
  have hh := check_iff.mp he
  apply orderOf_eq_of_pow_and_pow_div_prime (power_one_iff.mpr hh.2.2.1)
  intro q hq hqF h
  have hc := hh.2.2.2 q (Nat.mem_primeFactors.mpr ⟨hq,hqF,hf.ne'⟩)
  apply hp.coprime_iff_not_dvd.mp hc
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hh.1)).mp (power_one_iff.mp h).symm

/-- 在素数上，失败与实际阶太小等价。 -/
theorem pass_iff (hp : p.Prime) (g : (ZMod p)ˣ) :
    Pass p (g : ZMod p).val ↔ p < orderOf g ^ 3 := by
  refine ⟨?_, complete hp⟩
  rintro ⟨F,u,_,hc,he,_⟩
  have hf : 0 < F := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hc
  have : Fact p.Prime := ⟨hp⟩
  have h := order_at_prime hp he hf
  rw [ZMod.natCast_zmod_val, orderOf_units] at h
  rwa [h]

noncomputable def small (p T : ℕ) [NeZero p] : Finset (ZMod p)ˣ := by
  classical
  exact (univ : Finset (ZMod p)ˣ).filter (fun g => orderOf g ≤ T)

/-- 用单位根个数计数，允许不同的幂的根互相重叠。 -/
theorem small_bound [NeZero p] (hp : p.Prime) (T : ℕ) :
    (small p T).card ≤ (T + 1) * T / 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let roots (i : ℕ) := (univ : Finset (ZMod p)ˣ).filter (fun g => g ^ (i + 1) = 1)
  have hs : small p T ⊆ (range T).biUnion roots := by
    intro g hg
    have h₁ := orderOf_pos g
    have h₂ := (mem_filter.mp hg).2
    exact mem_biUnion.mpr ⟨orderOf g - 1,mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_univ _, by rw [Nat.sub_add_cancel h₁, pow_orderOf_eq_one]⟩⟩
  calc
    _ ≤ ∑ i ∈ range T, (roots i).card := (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ i ∈ range T, (i + 1) := sum_le_sum fun i _ =>
      IsCyclic.card_pow_eq_one_le (by omega)
    _ = ∑ i ∈ range (T+1), i := by rw [sum_range_succ, sum_add_distrib]; simp
    _ = _ := by rw [sum_range_id]; simp

end BitRace.EF.Criterion.LargeOrder

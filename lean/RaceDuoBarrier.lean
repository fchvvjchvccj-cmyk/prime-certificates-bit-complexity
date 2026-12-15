import RaceDuoReplay

/-! 成功字可达性与显式碰撞表的时间障碍。只限制确实存表或逐项付费的实现。 -/
namespace BitRace.PlusTrace.Duo
open Finset Replay

variable {p : ℕ} {t : Tree}

theorem Uniform.mass_bound (h : Uniform p t) [Fact p.Prime] (hb : 36 ≤ p.size) :
    (3:ℚ)/16 ≤ t.mass := by
  have hw : width p=p.size := by unfold width;omega
  have hc := h.good hb
  have hd := fullRate hb
  have he : (3:ℚ)*2^p.size ≤ 16*t.good.card := by
    exact_mod_cast (show 3*2^p.size ≤ 16*t.good.card by omega)
  have hz (z : Bits) (hl : z ∈ t.good) : weight z=1/2^p.size := by
    rw [weight,(h.len _).mp (mem_filter.mp hl).1,hw]
  rw [Tree.mass,sum_congr rfl hz,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by rwa [mul_comm _ (16:ℚ)])

theorem Uniform.reachable (h : Uniform p t) (hp : p.Prime) :
    ∃ z ∈ t.good, z.length=width p := by
  obtain ⟨a,ha,he⟩ := complete hp
  obtain ⟨z,hz,hr⟩ := encode ha
  exact ⟨z,mem_filter.mpr ⟨(h.len _).mpr hz,(h.accepts _).mpr ⟨hz,by rw [hr,he]⟩⟩,hz⟩

theorem beyond {b : ℕ} (hb : 192 ≤ b) : CM.U b < side (height b) := by
  have he : 32 ≤ height b := by unfold height;omega
  have hl : b ≤ 8*height b := by unfold height;omega
  have hv := (Nat.pow_le_pow_left hl 2).trans_lt (Batch.grows _ he)
  have hu := CM.U_upper b
  unfold side
  nlinarith

theorem overLimit {z : Bits} (hb : 192 ≤ p.size) (ht : side (height p.size) ≤ t.time z) :
    CM.V p.size < t.time z + 1 ∧ CM.U p.size < t.cost z := by
  have := (beyond hb).trans_le ht
  have := CM.V_le_U p.size
  unfold Tree.cost
  omega

theorem failure (h : Uniform p t) (hp : p.Prime) (hb : 192 ≤ p.size)
    (ht : ∀ z ∈ t.good, side (height p.size) ≤ t.time z) :
    (∃ z ∈ t.good, CM.V p.size < t.time z + 1) ∧ ¬ t.Pays p.size := by
  obtain ⟨z,hz,_⟩ := h.reachable hp
  refine ⟨⟨z,hz,(overLimit hb (ht z hz)).1⟩,?_⟩
  rw [h.cancel,not_lt]
  calc
    _ = ∑ _ ∈ t.good, CM.U p.size := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ w ∈ t.good, t.cost w := sum_le_sum fun w hw => (overLimit hb (ht w hw)).2.le
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

variable {S : Type} (P : Plan S)

/-- 对任意阈值都存在更长的实际素数输入，其成功叶导致两侧预算同时失效。 -/
theorem table (spec : ∀ n, Uniform n (P.tree n))
    (peak : ∀ n : ℕ, n.Prime → 192 ≤ n.size → ∀ z ∈ (P.tree n).good,
      side (height n.size) ≤ (Batch.Profile.stats P n z).peak) (L : ℕ) :
    ∃ n : ℕ, n.Prime ∧ L < n.size ∧
      (∃ z ∈ (P.tree n).good, CM.V n.size < (P.tree n).time z + 1) ∧
        ¬ (P.tree n).Pays n.size := by
  obtain ⟨n,hl,hp⟩ := Nat.exists_infinite_primes (2^max L 192)
  have hs : max L 192 < n.size := Nat.lt_size.mpr hl
  have hb : 192 ≤ n.size := by omega
  refine ⟨n,hp,by omega,failure (spec n) hp hb ?_⟩
  intro z hz
  have := peak n hp hb z hz
  apply le_trans _ (Batch.Profile.charged P n z)
  unfold Batch.Profile.charge
  omega

end BitRace.PlusTrace.Duo

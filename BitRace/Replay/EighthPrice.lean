import BitRace.Replay.EighthRate

/-! 保留任意一个三位模式。四步早退，少量晚退仍按 E2 上限支付。
    放行分支允许连八步恢复共用 11b²/20。 -/

namespace BitRace.Frame.Eighth
open Replay EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont
open Dispatch Dispatch.Job Finset

variable {K M p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
  (J : Job e d M S) {D : Finset Bits}

def Prices (p : ℕ) (D : Finset Bits) : Prop :=
  ∀ z, reached K M p z → z ∉ D →
    (J.yes p z = true → 20 * J.steps p z ≤ 11 * p.size^2) ∧
    (J.yes p z = false → J.steps p z ≤ 4)

theorem allowance {h u m y B : ℚ}
    (hb : 131072^2 ≤ B) (floor : 1/8 ≤ m+y)
    (common : 69*h ≤ B) (gain : 2*B < 3*u)
    (few : 262144*y < 1) :
    h + (11*B/20*m+4+B*y) < u*m := by
  have pos : 0 < m := by linarith
  have nn : 0 ≤ B := by linarith
  have a := mul_lt_mul_of_pos_right gain pos
  have z := mul_le_mul_of_nonneg_left floor nn
  have f := mul_le_mul_of_nonneg_left few.le nn
  linarith only [common,a,z,f,hb]

theorem mean (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime)
    (big : M ≤ p.size) (time : J.Remaining p 0)
    (sub : D ⊆ ((J.core hk hm).tree p).leaves) (cheap : Prices J p D) :
    let t := (J.core hk hm).tree p
    ∑ z ∈ t.leaves, weight z * (J.charged p z : ℚ) ≤
      11*(p.size:ℚ)^2/20*t.mass+4+(p.size:ℚ)^2*D.sum weight := by
  let C := J.core hk hm
  let t := C.tree p
  let u := (p.size:ℚ)^2
  have ho := no_even_prime hp (by omega)
  have cost (z : Bits) (hz : z ∈ t.leaves) :
      (J.charged p z : ℚ) ≤ (if t.accept z = true then 11*u/20 else 0) + 4 +
        (if z ∈ D then u else 0) := by
    have len := (C.leaf p z).mp hz
    have pos : 0 ≤ u := sq_nonneg _
    rw [charged]
    split
    · rw [Nat.cast_zero]
      split_ifs <;> linarith
    next ok =>
      have live : reached K M p z := ⟨big,ho,len,Bool.eq_false_iff.mpr ok⟩
      have yes : t.accept z = true ↔ J.yes p z = true := by
        rw [show t.accept z = C.yes p z from (C.spec p z len).2]
        exact (J.core_yes hk hm big len).trans (and_iff_right live)
      by_cases ex : z ∈ D
      · have top : (J.steps p z : ℚ) ≤ u := by
          unfold u
          exact_mod_cast Tolerant.hard_max J (by omega) time live
        rw [ite_eq_left ex]
        split <;> linarith
      rw [ite_eq_right ex,add_zero]
      split
      next h =>
        have step : 20*(J.steps p z:ℚ) ≤ 11*u := by
          unfold u
          exact_mod_cast (cheap z live ex).1 (yes.mp h)
        linarith
      next h =>
        rw [zero_add]
        exact_mod_cast (cheap z live ex).2 (Bool.eq_false_iff.mpr (mt yes.mpr h))
  have dd : D = t.leaves.filter (· ∈ D) := by
    ext z
    rw [mem_filter]
    exact ⟨fun hz => ⟨sub hz,hz⟩,And.right⟩
  change ∑ z ∈ t.leaves, weight z * (J.charged p z : ℚ) ≤ 11*u/20*t.mass+4+u*D.sum weight
  rw [show (4:ℚ)=4*t.leaves.sum weight by rw [t.mass_one,mul_one],
    Tree.mass,Tree.good,dd,sum_filter,sum_filter,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  refine le_trans (mul_le_mul_of_nonneg_left (cost z hz) (EF.weight_pos z).le) ?_
  by_cases win : t.accept z = true <;> by_cases mem : z ∈ D <;> simp [win,mem] <;> linarith

theorem pays (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime)
    (big : M ≤ p.size) (time : J.Remaining p 0) {i : Fin 8}
    (sub : D ⊆ ((J.core hk hm).tree p).leaves)
    (few : Few p D) (yes : Hits J p i D) (cheap : Prices J p D) :
    ((J.core hk hm).tree p).Pays p.size := by
  have hb : 131072 ≤ p.size := by omega
  have size : (131072:ℚ)^2 ≤ (p.size:ℚ)^2 := by exact_mod_cast Nat.pow_le_pow_left hb 2
  have pre : 69*(fixed K p.size : ℚ) ≤ (p.size:ℚ)^2 := by
    exact_mod_cast fixed_share hk (by omega : 236*69 ≤ K) (hm.trans big)
  have gain : 2*(p.size:ℚ)^2 < 3*(CM.U p.size:ℚ) := by
    exact_mod_cast (CM.two_sq_lt_three_V (by omega : 2048 ≤ p.size)).trans_le
      (Nat.mul_le_mul_left _ (CM.V_le_U _))
  have cap := allowance size (lower J hk hm big yes) pre gain (small hb few)
  have sum := mean J hk hm hp big time sub cheap
  apply (J.exact_retry hk hm hp big).mpr
  rw [Tree.bad_mass]
  linarith only [cap,sum]

variable {c : Fin 8 ≃ Column 3} (tag : Front d c) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (i : Fin 8)

/-- 只约束选中的成功执行。没通过门的输入甚至不必证明原后继的任何时限。 -/
theorem gated (hp : p.Prime) (big : M ≤ p.size) (time : (gate J tag hk hm i).Remaining p 0)
    (few : 2*(p.size:ℚ)*(1-((J.core hk hm).tree p).mass) < 1)
    (fast : ∀ z, reached K M p z → keep i z = true → J.yes p z = true →
      20*(J.steps p z + 8) ≤ 11*p.size^2) :
    (((gate J tag hk hm i).core hk hm).tree p).Pays p.size := by
  let t := (J.core hk hm).tree p
  apply pays _ hk hm hp big time _ _ (filtered J tag hk hm i big)
  · intro z live no
    have hit := filtered J tag hk hm i big z live.2.2.1
    constructor
    · intro y
      obtain ⟨keep',yes⟩ := Bool.and_eq_true_iff.mp y
      simpa only [gate,charge,keep',↓reduceIte] using fast z live keep' yes
    · intro y
      have ne : keep i z ≠ true := fun k => Bool.false_ne_true (y.symm.trans (hit k no).2)
      simp [gate,charge,ne]
  · intro z hz
    exact (((gate J tag hk hm i).core hk hm).leaf p z).mpr
      (((J.core hk hm).leaf p z).mp (mem_filter.mp hz).1)
  · rwa [Few,Tree.bad_mass]

end BitRace.Frame.Eighth

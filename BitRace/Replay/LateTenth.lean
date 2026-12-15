import BitRace.FixedFraction

/-! 成功比例至少十分之一时，允许少量真实的慢失败。
    所有叶仍受核验期限约束，不豁免任何过时叶。 -/

namespace BitRace.Dispatch.Job.Tolerant

open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep Finset

variable {b K M p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} (J : Job e d M S)

theorem allowance {h u m y : ℚ}
    (floor : 1 ≤ 10*m) (common : 69*h ≤ (b:ℚ)^2) (gain : 2*(b:ℚ)^2 < 3*u)
    (few : 4096*y ≤ 1) :
    h + ((b:ℚ)^2/2*m+(b:ℚ)^2/512*(1-m)+(b:ℚ)^2*y) < u*m := by
  have pos : 0 < m := by linarith
  have a := mul_lt_mul_of_pos_right gain pos
  have z := mul_le_mul_of_nonneg_left floor (sq_nonneg (b:ℚ))
  have f := mul_le_mul_of_nonneg_left few (sq_nonneg (b:ℚ))
  linarith only [common,a,z,f,sq_nonneg (b:ℚ)]

/-- 例外集可以与任意分支重合。这里只要求例外以外的字有不对称费用。 -/
def Bounds (p : ℕ) (D : Finset Bits) : Prop :=
  ∀ z, reached K M p z → z ∉ D →
    (J.yes p z = true → J.steps p z ≤ p.size^2/2) ∧
    (J.yes p z = false → J.steps p z ≤ p.size^2/512)

theorem hard_max (hb : 2048 ≤ p.size) (time : J.Remaining p 0)
    {z : Bits} (live : reached K M p z) : J.steps p z ≤ p.size^2 := by
  have late := time z live
  have hi := (CM.V_le_U _).trans_lt (CM.U_lt_mul_pred (by omega : 65 ≤ p.size))
  have w := WordScan.width_small (b := p.size) (by omega)
  rw [sq]
  rw [Nat.mul_sub,mul_one] at hi
  unfold WordScan.width at *
  omega

theorem bound_sum (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime)
    (big : M ≤ p.size) (time : J.Remaining p 0) {D : Finset Bits}
    (sub : D ⊆ ((J.core hk hm).tree p).leaves) (cheap : Bounds J p D) :
    let t := (J.core hk hm).tree p
    ∑ z ∈ t.leaves, weight z * (J.charged p z : ℚ) ≤
      (p.size:ℚ)^2/2*t.mass+(p.size:ℚ)^2/512*(1-t.mass)+(p.size:ℚ)^2*D.sum weight := by
  let C := J.core hk hm
  let t := C.tree p
  let u := (p.size:ℚ)^2
  have ho := no_even_prime hp (by omega)
  have cost (z : Bits) (hz : z ∈ t.leaves) :
      (J.charged p z : ℚ) ≤ (if t.accept z = true then u/2 else u/512) +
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
      · have top : (J.steps p z : ℚ) ≤ u := by unfold u;exact_mod_cast hard_max J (by omega) time live
        rw [ite_eq_left ex]
        split <;> linarith
      rw [ite_eq_right ex,add_zero]
      split
      next h =>
        have := (cheap z live ex).1 (yes.mp h)
        rw [le_div_iff₀ (by norm_num)]
        unfold u
        exact_mod_cast (by omega : J.steps p z * 2 ≤ p.size^2)
      next h =>
        have := (cheap z live ex).2 (Bool.eq_false_iff.mpr (mt yes.mpr h))
        rw [le_div_iff₀ (by norm_num)]
        unfold u
        exact_mod_cast (by omega : J.steps p z * 512 ≤ p.size^2)
  have dd : D = t.leaves.filter (· ∈ D) := by
    ext z
    rw [mem_filter]
    exact ⟨fun hz => ⟨sub hz,hz⟩,And.right⟩
  change ∑ z ∈ t.leaves, weight z * (J.charged p z : ℚ) ≤ u/2*t.mass+u/512*(1-t.mass)+u*D.sum weight
  rw [← t.bad_mass,Tree.mass,Tree.good,Tree.bad,dd,sum_filter,sum_filter,sum_filter,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  refine le_trans (mul_le_mul_of_nonneg_left (cost z hz) (EF.weight_pos z).le) ?_
  by_cases win : t.accept z = true <;> by_cases mem : z ∈ D <;> simp [win,mem] <;> linarith

theorem pays (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime)
    (big : M ≤ p.size) (time : J.Remaining p 0) (wins : J.Frequent hk hm 9 p)
    {D : Finset Bits} (sub : D ⊆ ((J.core hk hm).tree p).leaves)
    (few : 4096*(D.sum weight) ≤ 1) (cheap : Bounds J p D) :
    ((J.core hk hm).tree p).Pays p.size := by
  have floor : 1 ≤ 10*((J.core hk hm).tree p).mass := by
    simpa only [Frequent,Nat.cast_ofNat,show (9:ℚ)+1=10 by norm_num] using wins
  have pre : 69*(fixed K p.size : ℚ) ≤ (p.size:ℚ)^2 := by
    exact_mod_cast fixed_share hk (by omega : 236*69 ≤ K) (hm.trans big)
  have gain : 2*(p.size:ℚ)^2 < 3*(CM.U p.size:ℚ) := by
    exact_mod_cast (CM.two_sq_lt_three_V (by omega : 2048 ≤ p.size)).trans_le
      (Nat.mul_le_mul_left _ (CM.V_le_U _))
  have cap := allowance floor pre gain few
  have sum := bound_sum J hk hm hp big time sub cheap
  apply (J.exact_retry hk hm hp big).mpr
  rw [Tree.bad_mass]
  linarith only [cap,sum]

/-- 各输入可以使用不同的例外集。同一字只按实际叶的费用计算一次。 -/
theorem mixed [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (safe : J.Safe) (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p 0)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n 0)
    (freq : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Frequent hk hm 9 p)
    (cost : ∀ p : ℕ, p.Prime → M ≤ p.size → ∃ D, D ⊆ ((J.core hk hm).tree p).leaves ∧
      4096*D.sum weight ≤ 1 ∧ Bounds J p D) : D3.Frozen := by
  refine J.assemble (a := 0) (c := 0) hk hm safe ?_
    (fun p hp hb => (J.exact_deadline hk hm hb 0).mpr (e2 p hp hb))
    (fun n hn hb => (J.exact_deadline hk hm hb 0).mpr (e3 n hn hb))
  intro b hb p hp hs
  subst b
  obtain ⟨D,sub,few,cheap⟩ := cost p hp hb
  exact pays J hk hm hp hb (e2 p hp hb) (freq p hp hb) sub few cheap

end BitRace.Dispatch.Job.Tolerant

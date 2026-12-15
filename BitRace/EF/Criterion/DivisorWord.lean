import BitRace.EF.Criterion.DivisorBound
import BitRace.EF.Criterion.Executable

/-! 只在 p−1 的相关约数上并合单位根。也处理先投影到某个已认证部分的情形。
    使用约数和的仅是分析，不为机器增加求约数表或读取证书的步骤。 -/

namespace BitRace.EF.Criterion.LargeOrder

open Finset

def shortOrders (p m : ℕ) := m.divisors.filter fun d => d^3 ≤ p

variable {p w m u b : ℕ}

theorem bound_shortOrders (p m : ℕ) :
    ∑ d ∈ shortOrders p m, d ≤ m.divisors.card * 2^radius p.size := by
  have hh : p < (2^radius p.size)^3 := by
    rw [← pow_mul]
    exact (Nat.lt_size_self p).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold radius; omega))
  calc
    _ ≤ ∑ _ ∈ shortOrders p m, 2^radius p.size := by
      refine sum_le_sum (fun d hd => ?_)
      by_contra! h
      exact hh.not_ge ((Nat.pow_le_pow_left h.le 3).trans (mem_filter.mp hd).2)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))

theorem projected_count {I : Type} [NeZero p] (hp : p.Prime) (hu : m*u = p-1)
    (s : Finset I) (f : I → (ZMod p)ˣ) (hi : Set.InjOn f (s : Set I))
    (hb : ∀ i ∈ s, orderOf (f i ^ u)^3 ≤ p) :
    s.card ≤ u * ∑ d ∈ shortOrders p m, d := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hm : 0 < m := by
    have := hp.two_le
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hu
    omega
  have hu' : 0 < u := by
    have := hp.two_le
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hu
    omega
  let roots (d : ℕ) := (univ : Finset (ZMod p)ˣ).filter (fun g => g ^ (u*d) = 1)
  have hs : Set.MapsTo f (↑s) ↑((shortOrders p m).biUnion roots) := by
    intro i hx
    have h₁ : orderOf (f i) ∣ p-1 := by
      have h := orderOf_dvd_card (x := f i)
      rwa [ZMod.card_units] at h
    have h₂ : orderOf (f i ^ u) ∣ m := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← pow_mul,mul_comm,hu]
      exact orderOf_dvd_iff_pow_eq_one.mp h₁
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h₂,hm.ne'⟩,hb i hx⟩,
      mem_filter.mpr ⟨mem_univ _,by rw [pow_mul,pow_orderOf_eq_one]⟩⟩
  rw [Finset.mul_sum]
  apply (card_le_card_of_injOn f hs hi).trans
  apply card_biUnion_le.trans
  refine sum_le_sum (fun d hd => ?_)
  have h₁ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hm
  exact IsCyclic.card_pow_eq_one_le (by exact Nat.mul_pos hu' h₁)

theorem miss_sum (hp : p.Prime) (hw : 2 ^ w < p) :
    (misses p w).card ≤ ∑ d ∈ shortOrders p (p-1), d := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h₁ (i : Word w) : i.val + 1 < p := lt_of_le_of_lt i.isLt hw
  have cop (i : Word w) : (i.val + 1).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (h₁ i))).symm
  let f (i : Word w) := ZMod.unitOfCoprime (i.val + 1) (cop i)
  have val (i : Word w) : (f i : ZMod p).val = i.val + 1 := by
    rw [show (f i : ZMod p) = (↑(i.val + 1) : ZMod p) from ZMod.coe_unitOfCoprime _ _,
      ZMod.val_natCast_of_lt (h₁ i)]
  refine (projected_count hp (mul_one (p-1)) (misses p w) f ?_ ?_).trans (one_mul _).le
  · intro i _ j _ h
    have := (val i).symm.trans ((congrArg (fun x : (ZMod p)ˣ => (x : ZMod p).val) h).trans (val j))
    exact Fin.ext (Nat.succ.inj this)
  · intro i hi
    have hm : ¬ Pass p (i.val + 1) := (mem_filter.mp hi).2
    rw [← val i, pass_iff hp, not_lt] at hm
    rwa [pow_one]

end BitRace.EF.Criterion.LargeOrder

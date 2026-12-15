import BitRace.EF.Criterion.Tuples
import BitRace.EF.Criterion.Slim

/-! 允许共同缩放与部分阶投影。把所有失败字按其投影阶分组，仅对最大的一组
    计算整数乘积的重数。这个计数过程不在核验器里执行。 -/

namespace BitRace.EF.Criterion.Tuples

open Finset LargeOrder

variable {A : Finset ℕ} {p m u H r C : ℕ}

theorem short_lt {d : ℕ} (hd : d ∈ shortOrders p m) : d < 2^radius p.size := by
  have hh : p < (2^radius p.size)^3 := by
    rw [← pow_mul]
    exact (Nat.lt_size_self p).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold radius; omega))
  by_contra! h
  exact hh.not_ge ((Nat.pow_le_pow_left h 3).trans (mem_filter.mp hd).2)

theorem family_bound [NeZero p] (hp : p.Prime) (c : (ZMod p)ˣ) (hm : 0 < m) (hu : 0 < u)
    (pos : ∀ x ∈ A, 0 < x) (bound : ∀ x ∈ A, x < H)
    (roots : ∀ x ∈ A, ∃ d ∈ shortOrders p m, ((x : ZMod p) * c.val)^(u*d) = 1)
    (fit : H^(r+1) ≤ p) (ht : ∀ j, 0 < j → j < H^(r+1) → j.divisors.card ≤ C) :
    A.card^(r+1) ≤ m.divisors.card^(r+1) * (C^r * (u * 2^radius p.size)) := by
  classical
  let V := shortOrders p m
  let L (d : ℕ) := A.filter (fun x : ℕ => ((x : ZMod p)*c.val)^(u*d) = 1)
  have hv : V.Nonempty := ⟨1, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩,
    by rw [one_pow]; exact hp.pos⟩⟩
  obtain ⟨d,hd,hmax⟩ := exists_max_image V (fun e => (L e).card) hv
  have ha : A ⊆ V.biUnion L := by
    intro x hx
    obtain ⟨j,hj,hr⟩ := roots x hx
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,hr⟩⟩
  have hc : A.card ≤ m.divisors.card * (L d).card := by
    calc
      _ ≤ ∑ j ∈ V, (L j).card := (card_le_card ha).trans card_biUnion_le
      _ ≤ ∑ _ ∈ V, (L d).card := sum_le_sum hmax
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have hd' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hm
  have h₁ (x : ℕ) (hx : x ∈ L d) := pos x (mem_filter.mp hx).1
  have h₂ (x : ℕ) (hx : x ∈ L d) := bound x (mem_filter.mp hx).1
  have h₃ := distinct_values hp (Nat.mul_pos hu hd') c h₁ h₂
    (fun _ hx => (mem_filter.mp hx).2) fit
  apply (Nat.pow_le_pow_left hc (r+1)).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ ((pack_bound h₁ h₂ ht).trans
    (Nat.mul_le_mul_left _ (h₃.trans (Nat.mul_le_mul_left _ (short_lt hd).le))))

theorem root_of_failed [NeZero p] (hp : p.Prime) (hu : m*u = p-1)
    (g : (ZMod p)ˣ) (h : ¬ Pass p ((g^u : (ZMod p)ˣ) : ZMod p).val) :
    ∃ d ∈ shortOrders p m, (g : ZMod p)^(u*d) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : orderOf (g^u) ∣ m := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul,mul_comm,hu]
    have h' := orderOf_dvd_card (x := g)
    rw [ZMod.card_units] at h'
    exact orderOf_dvd_iff_pow_eq_one.mp h'
  have hm : m ≠ 0 := by
    intro he
    rw [he,zero_mul] at hu
    have := hp.two_le
    omega
  rw [pass_iff hp,not_lt] at h
  refine ⟨orderOf (g^u),mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hm⟩,h⟩,?_⟩
  rw [pow_mul,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]

theorem direct_root (hp : p.Prime) {x : ℕ} (hx : 0 < x) (hx' : x < p)
    (h : ¬ Pass p x) : ∃ d ∈ shortOrders p (p-1), (x : ZMod p)^d = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let g := ZMod.unitOfCoprime x (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hx hx')).symm
  have hv : (g : ZMod p) = x := ZMod.coe_unitOfCoprime _ _
  have hs := root_of_failed hp (mul_one (p-1)) g (by rw [pow_one,hv,ZMod.val_natCast_of_lt hx']; exact h)
  simpa only [hv,one_mul] using hs

end BitRace.EF.Criterion.Tuples
